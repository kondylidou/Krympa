//! Step removal: remove avoidable steps from a proof, without calling a prover.
//! A whole run does it at the end unless `--no-compress` is given.
//!
//! A superposition line is avoidable if every step that uses it can be derived
//! in one rewrite from the other equations instead; the search is the one the
//! Lean export checks steps with. Such lines, and then the lines nothing needs
//! any more, are dropped. The conjecture can also be derived again, including
//! when it is proved by a final one-step Twee block. The result can be checked
//! in Lean like any other proof file.

use crate::lean::{reachable, translate, Converter};
use crate::proof_file::{read_proof, Item, STEPS_HEADER, TWEE_MARKER};
use crate::regex_cache::cached_regex;
use crate::rewrite::{parse_equation, Fact, FactId, Library};
use std::collections::{BTreeSet, HashMap};

type Uses = HashMap<FactId, BTreeSet<FactId>>;

/// A proof without its avoidable steps.
pub struct Compressed {
    pub text: String,
    pub steps_before: usize,
    pub steps_after: usize,
}

/// Remove the avoidable steps of a proof. The result is translated once more,
/// so a proof whose steps no longer check is never returned.
pub fn compress(proof_text: &str) -> Result<Compressed, String> {
    let proof = read_proof(proof_text);
    let mut converter = Converter::new(&proof)?;
    converter.convert(&proof.items)?;
    let mut goal_uses = std::mem::take(&mut converter.library.used);
    if !converter.failures.is_empty() || !converter.assumed.is_empty() {
        let problems = [converter.failures.clone(), converter.assumed.clone()].concat();
        return Err(format!(
            "the proof does not check as it is: {}",
            problems.join("; ")
        ));
    }

    let goal = proof
        .conjecture
        .as_ref()
        .map(|(name, formula)| {
            let (lhs, rhs) = parse_equation(formula)?;
            Ok::<_, String>(Fact::new(name, &lhs, &rhs))
        })
        .transpose()?;
    let twee_goal = goal.as_ref().and_then(|_| {
        let fact = *goal_uses.first()?;
        let index = *converter.item_of.get(&fact)?;
        if index + 1 != proof.items.len() {
            return None;
        }
        let Item::Chain {
            block,
            is_lemma: false,
            steps,
            ..
        } = &proof.items[index]
        else {
            return None;
        };
        (steps.len() == 1
            && *block > 0
            && !proof.items[..index]
                .iter()
                .any(|i| matches!(i, Item::Chain { block: b, .. } if b == block)))
        .then_some((fact, *block))
    });
    if let Some((fact, _)) = twee_goal {
        goal_uses = converter.uses[&fact].clone();
    }

    // Lines between two Twee proofs may be reordered among themselves; number
    // those groups 0, 2, 4, ... and the Twee proofs 1, 3, ...
    let mut segment_of_item = Vec::with_capacity(proof.items.len());
    let mut segment = 0i64;
    for item in &proof.items {
        segment_of_item.push(match item {
            Item::Line { .. } => 2 * segment,
            Item::Axiom { block, .. } | Item::Chain { block, .. } => {
                segment = segment.max(*block as i64);
                2 * *block as i64 - 1
            }
        });
    }

    let facts: Vec<FactId> = converter
        .all_facts
        .iter()
        .copied()
        .filter(|fact| converter.item_of.contains_key(fact))
        .filter(|&fact| !twee_goal.is_some_and(|(goal, _)| fact == goal))
        .collect();
    let item = |fact: FactId| &proof.items[converter.item_of[&fact]];
    let mut proof_lines = Lines {
        facts: facts.clone(),
        axioms: converter.axiom_facts.clone(),
        segment: facts
            .iter()
            .map(|&fact| (fact, segment_of_item[converter.item_of[&fact]]))
            .collect(),
        is_line: facts.iter().map(|&f| (f, item(f).is_line())).collect(),
        citable: facts
            .iter()
            .map(|&f| (f, item(f).is_line() || !item(f).name().is_empty()))
            .collect(),
        removed: BTreeSet::new(),
    };
    let mut uses: Uses = facts
        .iter()
        .map(|&fact| (fact, converter.uses.get(&fact).cloned().unwrap_or_default()))
        .collect();

    // Raw Twee blocks are kept, so their premises must survive even if they
    // do not contribute to the conjecture. The final block can be replaced.
    let mut fixed: BTreeSet<_> = facts
        .iter()
        .filter(|&&fact| !item(fact).is_line())
        .flat_map(|fact| uses[fact].iter().copied())
        .collect();
    let mut final_block_inputs = BTreeSet::new();
    for ((block, _), &fact) in &converter.block_axioms {
        if twee_goal.is_some_and(|(_, goal_block)| *block == goal_block) {
            final_block_inputs.insert(fact);
        } else {
            fixed.insert(fact);
        }
    }
    // None keeps the original closing proof; Some records whether the new
    // proof needs a line or can close by instantiation alone.
    let mut new_goal = None;
    let live_from = |goal_uses: &BTreeSet<FactId>, new_goal: Option<bool>, uses: &Uses| {
        let mut roots: BTreeSet<_> = goal_uses.union(&fixed).copied().collect();
        if new_goal.is_none() {
            roots.extend(&final_block_inputs);
        }
        reachable(&roots, uses)
    };
    let line_count = |live: &BTreeSet<FactId>| {
        facts
            .iter()
            .filter(|&f| live.contains(f) && proof_lines.is_line[f])
            .count()
    };

    let mut changed = true;
    while changed {
        changed = false;
        let mut live = live_from(&goal_uses, new_goal, &uses);
        let candidates: Vec<FactId> = facts
            .iter()
            .rev()
            .copied()
            .filter(|f| proof_lines.is_line[f] && live.contains(f))
            .filter(|f| !proof_lines.removed.contains(f))
            .collect();
        for line in candidates {
            let used_by_goal = goal_uses.contains(&line)
                || (new_goal.is_none() && final_block_inputs.contains(&line));
            if fixed.contains(&line) || (used_by_goal && goal.is_none()) {
                continue;
            }
            let dependents: Vec<FactId> = facts
                .iter()
                .copied()
                .filter(|d| live.contains(d) && !proof_lines.removed.contains(d))
                .filter(|d| uses[d].contains(&line))
                .collect();
            if dependents.iter().any(|d| !proof_lines.is_line[d]) {
                continue; // a Twee proof cites it: keep
            }
            // Derive the dependents again one after the other, each seeing the
            // new derivations of the ones before it; otherwise two of them
            // could end up depending on each other.
            let mut trial = uses.clone();
            let mut derived_all = true;
            for dependent in dependents {
                let fact = converter.library.facts[dependent].clone();
                let pool = proof_lines.available(Some(dependent), line, &trial);
                let Some((cited, _)) = rederive(&mut converter.library, &fact, &pool) else {
                    derived_all = false;
                    break;
                };
                trial.insert(dependent, cited);
            }
            if derived_all {
                if used_by_goal {
                    let goal = goal.as_ref().unwrap();
                    let pool = proof_lines.available(None, line, &trial);
                    let Some((cited, explicit)) = rederive(&mut converter.library, goal, &pool)
                    else {
                        continue;
                    };
                    let goal_line = Some(explicit);
                    let next_live = live_from(&cited, goal_line, &trial);
                    // An implicit closing instance might have to become an
                    // explicit rewrite. Only do it if the total still drops.
                    if line_count(&next_live) + usize::from(explicit)
                        >= line_count(&live) + usize::from(new_goal.unwrap_or(twee_goal.is_some()))
                    {
                        continue;
                    }
                    goal_uses = cited;
                    new_goal = goal_line;
                }
                uses = trial;
                proof_lines.removed.insert(line);
                changed = true;
                live = live_from(&goal_uses, new_goal, &uses);
            }
        }
    }
    converter.library.used.clear();

    let keep: BTreeSet<FactId> = live_from(&goal_uses, new_goal, &uses)
        .into_iter()
        .filter(|fact| !proof_lines.removed.contains(fact))
        .collect();
    for &fact in &keep {
        if ancestors(fact, &uses).contains(&fact) {
            return Err(format!(
                "internal error: {} depends on itself",
                item(fact).name()
            ));
        }
    }
    let kept_lines: Vec<FactId> = facts
        .iter()
        .copied()
        .filter(|f| proof_lines.is_line[f] && keep.contains(f))
        .collect();

    // write the file again, with the kept lines in place of the old ones
    let mut name_of: HashMap<FactId, String> = facts
        .iter()
        .map(|&fact| (fact, item(fact).name().to_string()))
        .collect();
    for (_, name, fact) in &converter.hypotheses {
        name_of.insert(*fact, name.clone());
    }
    let mut by_segment: HashMap<i64, BTreeSet<FactId>> = HashMap::new();
    for &fact in &kept_lines {
        by_segment
            .entry(proof_lines.segment[&fact])
            .or_default()
            .insert(fact);
    }
    let cited_in_order: Vec<FactId> = [facts.clone(), converter.axiom_facts.clone()].concat();
    let dependencies = |used: &BTreeSet<FactId>| {
        cited_in_order
            .iter()
            .filter(|&cited| used.contains(cited))
            .map(|cited| name_of[cited].as_str())
            .collect::<Vec<_>>()
            .join(", ")
    };

    let line_re = cached_regex(r"^%\s*([A-Za-z_]\w*)\s*:");
    let (mut out, mut blocks, mut emitted) = (Vec::new(), 0i64, BTreeSet::new());
    let mut replacing_block = false;
    for line in proof_text.lines() {
        let stripped = line.trim();
        if stripped.starts_with(TWEE_MARKER) {
            blocks += 1;
            replacing_block =
                new_goal.is_some() && twee_goal.is_some_and(|(_, block)| blocks == block as i64);
        }
        if replacing_block {
            replacing_block = !stripped.starts_with("RESULT");
            continue;
        }
        if !line_re.is_match(stripped) && stripped != STEPS_HEADER {
            out.push(line.to_string());
            continue;
        }
        if !emitted.insert(2 * blocks) {
            continue;
        }
        let Some(group) = by_segment.get(&(2 * blocks)) else {
            continue;
        };
        out.push(STEPS_HEADER.to_string());
        for fact in dependencies_first(&facts, group, &uses) {
            out.push(format!(
                "% {}: {} | deps: {}",
                name_of[&fact],
                item(fact).formula(),
                dependencies(&uses[&fact])
            ));
        }
    }
    if new_goal == Some(true) {
        let (name, formula) = proof.conjecture.as_ref().unwrap();
        out.push(STEPS_HEADER.to_string());
        out.push(format!(
            "% {}: {} | deps: {}",
            name,
            formula,
            dependencies(&goal_uses)
        ));
    }
    let text = cached_regex(r"\n{3,}")
        .replace_all(&out.join("\n"), "\n\n")
        .into_owned()
        + "\n";
    let check = translate(&text, "the shortened proof")?;
    if !check.certified {
        return Err(format!(
            "the shortened proof does not check: {}",
            check.messages.join("; ")
        ));
    }
    Ok(Compressed {
        text,
        steps_before: converter.steps,
        steps_after: check.steps,
    })
}

/// A rederivation needs an explicit line if it rewrites or opens a witness;
/// otherwise the closing proof can just instantiate the cited equation.
fn rederive(
    library: &mut Library,
    fact: &Fact,
    pool: &[FactId],
) -> Option<(BTreeSet<FactId>, bool)> {
    let equation = (&fact.lhs, &fact.rhs);
    let default = fact.default_var();
    library.reset();
    let (_, rewrites, _) = library
        .justify(equation, pool, &default, false, None)
        .or_else(|| library.justify(equation, pool, &default, true, None))?;
    let explicit = rewrites != 0 || !library.opened.is_empty();
    Some((std::mem::take(&mut library.used), explicit))
}

/// What step removal needs to know about the proved equations.
struct Lines {
    facts: Vec<FactId>,
    axioms: Vec<FactId>,
    segment: HashMap<FactId, i64>,
    is_line: HashMap<FactId, bool>,
    /// whether other steps may cite it: lines and named Twee goals
    citable: HashMap<FactId, bool>,
    removed: BTreeSet<FactId>,
}

impl Lines {
    /// The equations `dependent` may be derived from without `line`: the
    /// axioms, and the citable equations before it that need neither
    /// `dependent` (that would be circular) nor `line` (it is being removed).
    /// `None` means the conjecture, after all the retained proof steps.
    fn available(&self, dependent: Option<FactId>, line: FactId, uses: &Uses) -> Vec<FactId> {
        let mut pool = self.axioms.clone();
        for &fact in &self.facts {
            if Some(fact) == dependent
                || fact == line
                || self.removed.contains(&fact)
                || !self.citable[&fact]
            {
                continue;
            }
            let before = dependent.is_none_or(|d| {
                self.segment[&fact] < self.segment[&d]
                    || (self.is_line[&fact] && self.segment[&fact] == self.segment[&d])
            });
            if !before {
                continue;
            }
            let needs = ancestors(fact, uses);
            if !dependent.is_some_and(|d| needs.contains(&d)) && !needs.contains(&line) {
                pool.push(fact);
            }
        }
        pool
    }
}

/// Everything `fact` depends on, directly or not.
fn ancestors(fact: FactId, uses: &Uses) -> BTreeSet<FactId> {
    let mut found = BTreeSet::new();
    let mut stack = vec![fact];
    while let Some(current) = stack.pop() {
        for &cited in uses.get(&current).into_iter().flatten() {
            if found.insert(cited) {
                stack.push(cited);
            }
        }
    }
    found
}

/// The facts of `group`, each after the ones it depends on, otherwise in proof order.
fn dependencies_first(facts: &[FactId], group: &BTreeSet<FactId>, uses: &Uses) -> Vec<FactId> {
    fn visit(
        fact: FactId,
        facts: &[FactId],
        group: &BTreeSet<FactId>,
        uses: &Uses,
        done: &mut BTreeSet<FactId>,
        out: &mut Vec<FactId>,
    ) {
        if done.contains(&fact) || !group.contains(&fact) {
            return;
        }
        done.insert(fact);
        for &cited in facts.iter().filter(|f| uses[&fact].contains(f)) {
            visit(cited, facts, group, uses, done, out);
        }
        out.push(fact);
    }
    let (mut done, mut out) = (BTreeSet::new(), Vec::new());
    for &fact in facts {
        visit(fact, facts, group, uses, &mut done, &mut out);
    }
    out
}
