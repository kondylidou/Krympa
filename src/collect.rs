//! Phases 1 and 2: prove the lemmas of Vampire's proof and shorten their proofs.
//!
//! A lemma is proved in three variants (big-step, small-step, abstracted) with
//! two provers, and the shortest proof is kept. `--variants` leaves some of
//! the variants out. `minimize` only ever looks at
//! the lemmas it can reach from its arrival candidates, so only those are
//! proved:
//!
//!   1. the arrival candidates of `minimize`: the last lemmas of the proof;
//!   2. the lemmas their proofs use, then the lemmas those use, and so on.
//!
//! "Uses" means what it means in `minimize`: the lemmas cited by the Twee
//! proof of the kept variant. With `--eager`, every lemma is proved instead.

use crate::execution::variants_in_use;
use crate::minimize::MAX_ARRIVAL_CANDIDATES;
use crate::provers::{proof_length, prove_lemmas, prove_lemmas_into, reset_proof_dir};
use crate::regex_cache::cached_regex;
use crate::utils::*;
use regex::Regex;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::Path;

const LEMMAS_DIR: &str = "lemmas";
const PROOFS_DIR: &str = "proofs";

/// Write the lemmas of the Vampire proof, prove them and shorten the
/// small-step proofs. Produces `summary.json` for `minimize`.
pub fn collect(vampire_file: &str, summary_file: &str, suffix: &str, eager: bool) {
    if eager {
        collect_every_lemma(vampire_file, suffix);
        shorten_proofs(summary_file);
    } else {
        collect_needed_lemmas(vampire_file, summary_file, suffix);
    }
}

/// `--eager`: prove every lemma, whether the search can use it or not.
fn collect_every_lemma(vampire_file: &str, suffix: &str) {
    crate::klog_info!("[INFO] Phase 1: Collection");
    let all_lemma_files = extract_lemma_files(vampire_file);
    let results = prove_lemmas(&all_lemma_files, &["vampire", "twee"], PROOFS_DIR);
    crate::klog_info!("[INFO] Phase 1 summary: {} lemmas proved.", results.len());
    save_summary(&results, suffix);
}

/// Prove the lemmas that `minimize` can reach, and shorten their proofs.
fn collect_needed_lemmas(vampire_file: &str, summary_file: &str, suffix: &str) {
    let started = std::time::Instant::now();
    crate::klog_info!("[INFO] Phase 1: Collection of the lemmas the search can use");
    let mut lemmas = Lemmas::extract(vampire_file);
    if let Err(why) = lemmas.prove_arrival_candidates() {
        // Nothing to search with: `minimize` then keeps Vampire's proof.
        crate::klog_debug!("[DEBUG] No lemmas collected: {}", why);
        save_summary(&HashMap::new(), suffix);
        return;
    }
    lemmas.prove_reachable();
    save_summary(&lemmas.proved, suffix);

    // Shortening proves some lemmas again from abstracted statements. Such a
    // proof may use a lemma that was not needed before, so close up again.
    loop {
        shorten_proofs(summary_file);
        if lemmas.prove_reachable() == 0 {
            break;
        }
        save_summary(&lemmas.proved, suffix);
    }

    // every variant in use with each of the two provers
    let runs_per_lemma = 2 * variants_in_use().len();
    crate::klog_info!(
        "[INFO] Proved {} of {} lemmas ({} prover runs instead of {}) in {:.0} s",
        lemmas.attempted.len(),
        lemmas.files.len(),
        runs_per_lemma * lemmas.attempted.len(),
        runs_per_lemma * lemmas.files.len(),
        started.elapsed().as_secs_f64()
    );
}

/// Write the lemma problems of the Vampire proof in all three variants
/// (big-step, small-step, abstracted) and return the files of the variants in
/// use, which are the ones to prove. Nothing is proved here.
fn extract_lemma_files(proof_file: &str) -> Vec<String> {
    let lemmas_dir = "lemmas".to_string();

    if Path::new(&lemmas_dir).exists() {
        for entry in fs::read_dir(&lemmas_dir).expect("Failed to read lemmas directory") {
            let entry = entry.expect("Failed to read directory entry");
            if entry.path().is_file() {
                fs::remove_file(entry.path()).expect("Failed to remove old lemma file");
            }
        }
        crate::klog_debug!("[DEBUG] Cleaned lemmas directory.");
    }

    let modes = ["big-step", "small-step", "abstracted"];
    let in_use = variants_in_use();
    if in_use.len() < modes.len() {
        crate::klog_info!("[INFO] Lemma variants in use: {}", in_use.join(", "));
    }
    let mut all_lemma_files = Vec::new();

    for mode in &modes {
        let mode_dir = format!("{}/{}", lemmas_dir, mode);
        if Path::new(&mode_dir).exists() {
            fs::remove_dir_all(&mode_dir).expect("Failed to clean mode directory");
        }
        fs::create_dir_all(&mode_dir).expect("Failed to create mode directory");

        // run OCaml parser to extract lemmas for the given mode
        run_ocaml_parser(proof_file, mode).unwrap_or_else(|problem| {
            panic!("Failed to extract lemmas for mode '{}': {}", mode, problem)
        });

        // move extracted lemma files to mode directory
        for entry in fs::read_dir(&lemmas_dir).expect("Failed to read lemmas directory") {
            let path = entry.expect("Failed to read entry").path();
            if path.extension().map(|ext| ext == "p").unwrap_or(false) {
                let filename = path.file_name().unwrap();
                let new_path = Path::new(&mode_dir).join(filename);
                fs::rename(&path, &new_path).expect("Failed to move lemma file");
                if is_existential(&new_path) {
                    // A turned step of the refutation can be an existential
                    // statement. It is not an equation, so it is no lemma.
                    crate::klog_debug!("[DEBUG] Not a lemma: {}", new_path.display());
                    fs::remove_file(&new_path).expect("Failed to remove lemma file");
                    continue;
                }
                // The statements of the other variants are still read later
                // on, so their files stay. They are just not proved.
                if in_use.contains(mode) {
                    all_lemma_files.push(new_path.to_string_lossy().to_string());
                }
            }
        }
    }

    all_lemma_files
}

/// True if the conjecture of a lemma file (its last formula) has an existential quantifier.
fn is_existential(lemma_file: &Path) -> bool {
    fs::read_to_string(lemma_file)
        .map(|text| text.rsplit("conjecture").next().unwrap_or("").contains('?'))
        .unwrap_or(false)
}

/// Save what was proved as `summary_<suffix>.json` for the later phases.
fn save_summary(results: &HashMap<u32, (String, String, String)>, suffix: &str) {
    let mut lemma_nums: Vec<u32> = results.keys().cloned().collect();
    lemma_nums.sort();
    crate::klog_debug!(
        "[DEBUG] Proved lemma ids: {}",
        lemma_nums
            .iter()
            .map(|n| format!("lemma_{:04}", n))
            .collect::<Vec<_>>()
            .join(", ")
    );

    // save summary for Phase 2
    let summary_file = format!("output/summary_{}.json", suffix);
    let summary_json = serde_json::to_string_pretty(results).expect("Failed to serialize results");
    fs::write(&summary_file, summary_json).expect("Failed to save summary.json");
    crate::klog_debug!(
        "[DEBUG] Phase 1 complete. Summary saved to '{}'.",
        summary_file
    );
}

/// The lemmas of a Vampire proof and what has been proved of them so far.
struct Lemmas {
    /// lemma number -> its problem files, one for each variant in use
    files: BTreeMap<u32, Vec<String>>,
    /// lemma number -> (kept variant, prover, proof), as in `summary.json`
    proved: HashMap<u32, (String, String, String)>,
    attempted: BTreeSet<u32>,
}

impl Lemmas {
    fn extract(vampire_file: &str) -> Self {
        let mut files: BTreeMap<u32, Vec<String>> = BTreeMap::new();
        for file in extract_lemma_files(vampire_file) {
            if let Some(number) = lemma_number(&file) {
                files.entry(number).or_default().push(file);
            }
        }
        reset_proof_dir(PROOFS_DIR);
        Lemmas {
            files,
            proved: HashMap::new(),
            attempted: BTreeSet::new(),
        }
    }

    /// Prove the given lemmas in every variant in use; returns the ones that
    /// were proved.
    fn prove(&mut self, numbers: &BTreeSet<u32>) -> BTreeSet<u32> {
        let files: Vec<String> = numbers
            .iter()
            .filter_map(|n| self.files.get(n))
            .flatten()
            .cloned()
            .collect();
        self.attempted.extend(numbers);
        let results = prove_lemmas_into(&files, &["vampire", "twee"], PROOFS_DIR);
        let proved = results.keys().copied().collect();
        self.proved.extend(results);
        proved
    }

    /// The arrival candidates of `minimize`: going back from the end of the
    /// proof, the first lemmas that have no Skolem constant and can be proved.
    fn prove_arrival_candidates(&mut self) -> Result<(), String> {
        let skolem = cached_regex(r"\bsK\d+\b");
        let mut candidates = Vec::new();
        for number in self.files.keys().rev() {
            let statement = load_lemma(LEMMAS_DIR, &format!("big_step_lemma_{:04}", number))?;
            if !skolem.is_match(&statement) {
                candidates.push(*number);
            }
        }
        let mut found = 0;
        let mut next = candidates.into_iter();
        while found < MAX_ARRIVAL_CANDIDATES {
            let batch: BTreeSet<u32> = next.by_ref().take(MAX_ARRIVAL_CANDIDATES - found).collect();
            if batch.is_empty() {
                break;
            }
            found += self.prove(&batch).len();
        }
        Ok(())
    }

    /// Prove every lemma that a proved lemma uses, until nothing new turns up.
    /// Returns how many lemmas were attempted.
    fn prove_reachable(&mut self) -> usize {
        let mut attempted = 0;
        loop {
            let wanted: BTreeSet<u32> = self
                .proved
                .iter()
                .flat_map(|(number, (variant, _, _))| used_lemmas(*number, variant))
                .filter(|n| self.files.contains_key(n) && !self.attempted.contains(n))
                .collect();
            if wanted.is_empty() {
                return attempted;
            }
            attempted += wanted.len();
            self.prove(&wanted);
        }
    }
}

/// The lemmas that the kept proof of a lemma uses, read the way `minimize`
/// reads them: from the Twee proof of the kept variant, if there is one.
fn used_lemmas(number: u32, variant: &str) -> BTreeSet<u32> {
    let twee_proof = Path::new(PROOFS_DIR)
        .join("twee_tmp")
        .join(format!("{}_twee.proof", variant));
    let mut used = fs::read_to_string(twee_proof)
        .map(|proof| cited_lemmas(&proof))
        .unwrap_or_default();
    used.remove(&number);
    used
}

/// Numbers of the lemmas a Twee proof cites as axioms or goals.
pub fn cited_lemmas(twee_proof: &str) -> BTreeSet<u32> {
    cached_regex(r"(?m)^\s*(?:Axiom|Goal)\s+\d+\s+\(lemma_(\d+)\)")
        .captures_iter(twee_proof)
        .filter_map(|caps| caps[1].parse().ok())
        .collect()
}

/// `lemmas/small-step/small_step_lemma_0021.p` -> 21
fn lemma_number(file: &str) -> Option<u32> {
    let stem = Path::new(file).file_stem()?.to_str()?;
    stem.rsplit('_').next()?.parse().ok()
}

/// Phase 2: Shorten history proofs by replacing history lemmas with abstract lemmas
/// and rerunning provers on updated files.
fn shorten_proofs(summary_file: &str) {
    crate::klog_info!("[INFO] Phase 2: Shorten small-step proofs");

    let lemmas_dir = "lemmas".to_string();
    let proofs_dir = "proofs".to_string();
    let tmp_dirs = [
        ("vampire", "proofs/vampire_tmp".to_string()),
        ("twee", "proofs/twee_tmp".to_string()),
    ];

    let summary_data: HashMap<u32, (String, String, String)> = serde_json::from_str(
        &fs::read_to_string(summary_file).expect("Failed to read summary.json"),
    )
    .expect("Failed to parse summary.json");

    // map abstract lemma number -> formula
    let mut abstract_map: HashMap<u32, String> = HashMap::new();
    for (&n, (mode, _, _)) in &summary_data {
        if mode.starts_with("abstracted") {
            let lemma_name = format!("abstracted_lemma_{:04}", n);
            let formula = match load_lemma(&lemmas_dir, &lemma_name) {
                Ok(f) => f,
                Err(err) => {
                    crate::klog_warn!("[WARN] Missing lemma {}: {}", lemma_name, err);
                    continue;
                }
            };
            crate::klog_debug!("[DEBUG] Abstract_{:04} formula extracted", n);
            abstract_map.insert(n, formula);
        }
    }

    let history_to_update: Vec<u32> = summary_data
        .iter()
        .filter(|(_, (mode, _, _))| mode.starts_with("small_step"))
        .map(|(n, _)| *n)
        .collect();

    crate::klog_debug!(
        "[DEBUG] Small-step files to update: {}",
        history_to_update.len()
    );

    let block_re = Regex::new(r"(?s)(fof\(lemma_(\d{4}),\s*lemma\s*,.*?\)\s*\.)").unwrap();
    // replace history lemmas with abstract formulas
    // only files that actually change need to be proved again
    let mut changed: Vec<u32> = Vec::new();
    for &history_file_num in &history_to_update {
        let history_file = format!(
            "{}/small-step/small_step_lemma_{:04}.p",
            lemmas_dir, history_file_num
        );
        let mut content = fs::read_to_string(&history_file)
            .unwrap_or_else(|_| panic!("Failed to read {}", history_file));

        let mut replaced_any = false;

        content = block_re
            .replace_all(&content, |caps: &regex::Captures| {
                let lemma_num: u32 = caps[2].parse().unwrap();
                if let Some(formula) = abstract_map.get(&lemma_num) {
                    crate::klog_debug!(
                        "[DEBUG] Replacing lemma_{:04} in history file {}",
                        lemma_num,
                        history_file_num
                    );
                    replaced_any = true;
                    format!("fof(lemma_{:04}, lemma,\n    {}\n).", lemma_num, formula)
                } else {
                    caps[1].to_string()
                }
            })
            .to_string();

        if replaced_any {
            fs::write(&history_file, content)
                .unwrap_or_else(|_| panic!("Failed to write {}", history_file));
            changed.push(history_file_num);
        }
    }

    // An unchanged file is the exact problem Phase 1 already solved, so proving
    // it again can only reproduce the proof that is already in `proofs_dir`.
    crate::klog_debug!(
        "[DEBUG] Small-step files changed by abstraction: {} of {}",
        changed.len(),
        history_to_update.len()
    );
    if changed.is_empty() {
        return;
    }

    // rerun provers on updated history files
    let updated_files: Vec<String> = changed
        .iter()
        .map(|n| format!("{}/small-step/small_step_lemma_{:04}.p", lemmas_dir, n))
        .collect();

    let provers = ["vampire", "twee"];
    fs::create_dir_all("tmp").expect("Failed to create tmp directory");
    let updated_results = prove_lemmas(&updated_files, &provers, "tmp"); // tmp root

    crate::klog_debug!(
        "[DEBUG] Updated small-step proofs: {}",
        updated_results.len()
    );
    for (n, (mode, prover, proof)) in &updated_results {
        crate::klog_debug!(
            "[DEBUG] small_step_lemma_{:04} (mode: {}): '{}' with {} steps",
            n,
            mode,
            prover,
            proof_length(prover, proof)
        );

        // find prover-specific tmp dir
        let tmp_dir = tmp_dirs
            .iter()
            .find(|(p, _)| p == prover)
            .map(|(_, path)| path)
            .expect("Prover tmp dir not found");

        // tmp folder filename
        let proof_file_tmp =
            Path::new(tmp_dir).join(format!("small_step_lemma_{:04}_{}.proof", n, prover));
        fs::write(&proof_file_tmp, proof)
            .unwrap_or_else(|_| panic!("Failed to write proof file {}", proof_file_tmp.display()));

        // main proofs folder filename (same naming convention)
        let proof_file_main =
            Path::new(&proofs_dir).join(format!("small_step_lemma_{:04}_{}.proof", n, prover));
        fs::write(&proof_file_main, proof)
            .unwrap_or_else(|_| panic!("Failed to write proof file {}", proof_file_main.display()));
    }
}

/// `group`: structural analysis of proofs. Groups lemmas by shared axioms
/// and saves results in a text file.
pub fn structural_groups(summary_file: &str) {
    use std::{collections::HashMap, fs, path::Path};

    crate::klog_info!("[INFO] Structural analysis");

    let proofs_dir = "proofs".to_string();
    let output_groups_file = "output/structural_groups.txt".to_string();

    // load summary.json
    let summary_data: HashMap<u32, (String, String, String)> = serde_json::from_str(
        &fs::read_to_string(summary_file).expect("Failed to read summary.json"),
    )
    .expect("Failed to parse summary.json");

    if summary_data.is_empty() {
        crate::klog_info!("[INFO] No proofs found in summary.json. Run `collect` first.");
        return;
    }

    let mut groups_output = String::new();
    groups_output.push_str("=== Structural Groups ===\n");

    // maps: key -> {lemma numbers}, key → {axioms}
    let mut groups: HashMap<String, Vec<u32>> = HashMap::new();
    let mut key_to_axioms: HashMap<String, Vec<String>> = HashMap::new();

    for (&lemma_num, (mode, prover, proof_text)) in &summary_data {
        // construct proof path: <proofs_dir>/<mode>_<prover>.proof
        let proof_path = format!("{}/{}_{}.proof", proofs_dir, mode, prover);

        let proof_content = if Path::new(&proof_path).exists() {
            fs::read_to_string(&proof_path).unwrap_or_else(|_| proof_text.clone())
        } else {
            proof_text.clone()
        };

        // extract axiom names from the proof
        let axioms = extract_axioms(&proof_content);

        if axioms.is_empty() {
            groups_output.push_str(&format!(
                "[WARN] lemma_{:04} has no recognizable axioms.\n",
                lemma_num
            ));
            continue;
        }

        // normalize: sorted axiom list becomes the key
        let mut key_vec: Vec<String> = axioms.iter().cloned().collect();
        key_vec.sort();
        let key = key_vec.join("|");

        key_to_axioms.insert(key.clone(), key_vec);
        groups.entry(key).or_default().push(lemma_num);
    }

    // print only real groups (with more than 1 lemma)
    for (key, lemmas) in &groups {
        if lemmas.len() > 1 {
            groups_output.push_str(&format!("\n[GROUP] Lemmas {:?}\n", lemmas));
            if let Some(axioms) = key_to_axioms.get(key) {
                groups_output.push_str("  Shared axioms:\n");
                for ax in axioms {
                    groups_output.push_str(&format!("    - {}\n", ax));
                }
            }
        }
    }

    // save the output to structural_groups.txt
    fs::write(&output_groups_file, groups_output)
        .expect("Failed to save structural groups to file");
    crate::klog_info!(
        "[INFO] Structural analysis complete. Groups saved to '{}'.",
        output_groups_file
    );
}

fn run_ocaml_parser(proof_file: &str, mode: &str) -> Result<(), String> {
    let parser_path = "ocaml_install/tptp_parser".to_string();
    let output = std::process::Command::new(parser_path)
        .arg(proof_file)
        .arg(mode)
        .output()
        .map_err(|e| format!("Failed to run OCaml parser executable: {}", e))?;

    if !output.status.success() {
        return Err(format!(
            "OCaml parser failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    crate::klog_debug!("{}", String::from_utf8_lossy(&output.stdout));
    Ok(())
}

fn normalize_axiom(s: &str) -> String {
    s.replace([' ', '\n'], "")
        .replace("X0", "X")
        .replace("X1", "X")
        .replace("X2", "X")
        .replace("X3", "X")
        .replace("X4", "X")
        .replace("X5", "X")
        .replace("X6", "X")
        .replace("X7", "X")
        .replace("X8", "X")
        .replace("X9", "X")
        .replace("[input]", "")
        .trim()
        .to_string()
}

fn extract_axioms(proof_text: &str) -> HashSet<String> {
    let re_twee = Regex::new(r"(?m)^Axiom\s+\d+\s*\(.*?\):\s*(.*?)\.").unwrap();
    let re_vampire = Regex::new(r"(?m)^\d*\.?\s*! \[.*?\] : (.*?) \[input\]").unwrap();

    let mut set = HashSet::new();
    for cap in re_twee.captures_iter(proof_text) {
        set.insert(normalize_axiom(&cap[1]));
    }
    for cap in re_vampire.captures_iter(proof_text) {
        set.insert(normalize_axiom(&cap[1]));
    }
    set
}
