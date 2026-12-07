use krympa::compress::compress;
use krympa::lean::translate;
use krympa::rewrite::{parse_equation, parse_term, Fact, Library};

/// Equation 102 implies equation 617: the second line only restates the first.
const PROOF: &str = "\
% === Input Problem ===
fof(a1, axiom,
    ! [X0, X1] :
        (X0 = op(X0,op(op(X0,X1),X1)))
).

fof(conjecture0, conjecture,
    ! [X0, X1] :
        (X0 = op(X0,op(X0,op(op(X0,X1),X1))))
).


% === Superposition Steps ===
% lemma_0001: op(X0,op(X0,op(op(X0,X1),X1))) = X0 | deps: a_1: ! [X0,X1] : X0 = op(X0,op(op(X0,X1),X1))

% === Superposition Steps ===
% lemma_0001: ! [X0,X1] : X0 = op(X0,op(X0,op(op(X0,X1),X1))) | deps: lemma_0001, lemma_0001
";

#[test]
fn terms_over_op_are_parsed_and_others_rejected() {
    assert!(parse_term("op(X0, op(X1,X0))").is_ok());
    assert!(parse_term("op(X0,X1) X2").is_err());
    assert!(parse_term("mult(X0,X1)").is_err());
    assert!(parse_equation("! [X0] : (X0 = op(X0,X0))").is_ok());
}

#[test]
fn one_rewrite_is_found_and_two_are_not() {
    let (lhs, rhs) = parse_equation("op(X,X) = X").unwrap();
    let mut library = Library::default();
    let idempotence = library.add(Fact::new("idem", &lhs, &rhs));

    // op(op(a,a), b) = op(a, b): one rewrite inside the left argument
    let (s, t) = parse_equation("op(op(A,A),B) = op(A,B)").unwrap();
    let found = library.justify((&s, &t), &[idempotence], "a", true, None);
    let (proof, rewrites, _) = found.expect("one rewrite suffices");
    assert_eq!(rewrites, 1);
    assert!(proof.contains("congrArg"), "{}", proof);

    // op(op(op(a,a),a), b) = op(a, b) needs two rewrites
    let (s, t) = parse_equation("op(op(op(A,A),A),B) = op(A,B)").unwrap();
    assert!(library
        .justify((&s, &t), &[idempotence], "a", true, None)
        .is_none());
}

#[test]
fn every_step_of_a_proof_becomes_a_proof_term() {
    let translation = translate(PROOF, "proof.out").unwrap();
    assert!(translation.certified, "{:?}", translation.messages);
    assert_eq!(translation.steps, 2);
    assert!(!translation.lean.contains("sorry"));
    assert!(translation
        .lean
        .contains("theorem Equation_a1_implies_Equation_conjecture0"));
}

#[test]
fn a_restated_lemma_is_removed() {
    let shorter = compress(PROOF).unwrap();
    assert_eq!((shorter.steps_before, shorter.steps_after), (2, 1));
    assert!(shorter.text.contains("| deps: a1"), "{}", shorter.text);
    assert!(translate(&shorter.text, "shorter.out").unwrap().certified);
}

#[test]
fn a_one_step_twee_goal_can_be_rederived() {
    let proof = include_str!("../lean/Proof/krympa_proof_15.out");
    let shorter = compress(proof).unwrap();
    assert_eq!((shorter.steps_before, shorter.steps_after), (15, 14));
    assert!(!shorter.text.contains("lemma_0018"));
    let after = translate(&shorter.text, "shorter.out").unwrap();
    assert!(after.certified, "{:?}", after.messages);
    assert_eq!(
        after.messages[0],
        "14 proof steps: 14 rewrite a subterm, 0 only instantiate an earlier equation"
    );
}

#[test]
fn the_conjecture_can_close_directly_from_an_axiom() {
    let proof = "\
fof(a1, axiom, ! [X] : (op(X,X) = X)).
fof(conjecture0, conjecture, ! [X] : (op(op(X,X),op(X,X)) = op(X,X))).
% lemma_0001: op(X,X) = X | deps: a1
";
    let shorter = compress(proof).unwrap();
    assert_eq!((shorter.steps_before, shorter.steps_after), (1, 0));
    assert!(translate(&shorter.text, "shorter.out").unwrap().certified);
}

#[test]
fn rederiving_the_conjecture_must_save_a_step() {
    let proof = "\
fof(a1, axiom, ! [X] : (op(X,X) = X)).
fof(conjecture0, conjecture, ! [X,Y] : (op(op(X,X),Y) = op(X,Y))).
% lemma_0001: op(op(X,X),Y) = op(X,Y) | deps: a1
";
    let shorter = compress(proof).unwrap();
    assert_eq!((shorter.steps_before, shorter.steps_after), (1, 1));
    assert!(shorter.text.contains("% lemma_0001:"));
}

#[test]
fn a_retained_twee_block_keeps_its_premises() {
    let proof = "\
fof(a1, axiom, ! [X] : (op(X,X) = X)).
fof(conjecture0, conjecture, ! [X,Y] : (op(op(op(X,X),X),Y) = op(X,Y))).
% lemma_0001: op(op(X,X),Y) = op(X,Y) | deps: a1
% lemma_0002: op(X,op(Y,Y)) = op(X,Y) | deps: a1

The conjecture is true! Here is a proof.

Axiom 1 (lemma_0001): op(op(X,X),Y) = op(X,Y).
Axiom 2 (lemma_0002): op(X,op(Y,Y)) = op(X,Y).

Goal 1 (conjecture0): op(op(op(X,X),X),Y) = op(X,Y).
Proof:
  op(op(op(X,X),X),Y)
= { by axiom 1 }
  op(op(X,X),Y)
= { by axiom 1 }
  op(X,Y)

RESULT: Theorem (the conjecture is true).
";
    let shorter = compress(proof).unwrap();
    assert_eq!((shorter.steps_before, shorter.steps_after), (4, 4));
    assert!(shorter.text.contains("% lemma_0002:"));
    assert!(shorter.text.contains("Goal 1 (conjecture0)"));
    assert!(translate(&shorter.text, "shorter.out").unwrap().certified);
}

#[test]
fn a_step_that_is_not_one_rewrite_is_reported() {
    // the second line claims what no rewrite can give
    let broken = PROOF.replace(
        "% lemma_0001: ! [X0,X1] : X0 = op(X0,op(X0,op(op(X0,X1),X1))) | deps: lemma_0001, lemma_0001",
        "% lemma_0002: X0 = X1 | deps: lemma_0001",
    );
    let translation = translate(&broken, "broken.out").unwrap();
    assert!(!translation.certified);
    assert!(translation.lean.contains("sorry"));
    assert!(compress(&broken).is_err());
}

/// Equation 1842 implies equation 1477, reduced: `l3` follows from `l2` or,
/// in one rewrite, from `l4`, which itself comes from `l2`. Removing `l2`
/// must not leave `l4` behind without its derivation.
#[test]
fn a_removed_line_is_not_needed_by_its_replacement() {
    let proof = std::fs::read_to_string("tests/data/proof_1842_1477.out").unwrap();
    let before = translate(&proof, "proof.out").unwrap();
    assert!(before.certified);
    let shorter = compress(&proof).unwrap();
    assert!(shorter.steps_after <= shorter.steps_before);
    let after = translate(&shorter.text, "shorter.out").unwrap();
    assert!(after.certified, "{:?}\n{}", after.messages, shorter.text);
    // every premise a line lists is still in the file
    for line in shorter.text.lines().filter(|l| l.starts_with("% lemma_")) {
        let deps = line.split_once("| deps:").unwrap().1;
        for dep in deps
            .split(", ")
            .map(str::trim)
            .filter(|d| d.starts_with("lemma_"))
        {
            let name = dep.split(':').next().unwrap();
            assert!(
                shorter.text.contains(&format!("% {}:", name)),
                "{} is cited but not derived:\n{}",
                name,
                shorter.text
            );
        }
    }
}

/// Equation 650 implies equation 448, as Vampire 5.0.1 on macOS starts it: a
/// Twee section proves the lemma `conjecture_0038`, and three superposition
/// lines list it as their premise. A lemma named `conjecture_…` is a premise
/// like any other, so no line may be reported as needing an unlisted one.
#[test]
fn a_lemma_named_conjecture_is_a_listed_premise() {
    let proof = std::fs::read_to_string("tests/data/proof_650_448.out").unwrap();
    let translation = translate(&proof, "proof.out").unwrap();
    assert!(translation.certified, "{:?}", translation.messages);
    assert_eq!(translation.steps, 27);
    assert!(
        !translation
            .messages
            .iter()
            .any(|m| m.contains("also needs")),
        "{:?}",
        translation.messages
    );
}

/// Equation 469 implies equation 603. The line `lemma_0002` is `lemma_0001`
/// with the axiom applied at two of the eleven occurrences of `X1`. The side
/// to which the axiom rewrites is a variable, so it also fits the whole left
/// side of the line. The search must give that up when the right side does
/// not follow.
#[test]
fn a_rewrite_at_some_of_many_occurrences_is_found() {
    let proof = std::fs::read_to_string("tests/data/proof_469_603.out").unwrap();
    let translation = translate(&proof, "proof.out").unwrap();
    assert!(translation.certified, "{:?}", translation.messages);
    assert!(!translation.lean.contains("sorry"));
    assert!(translation
        .lean
        .contains("one rewrite with op_law at 2 occurrences, closed by lemma_1"));
    assert!(compress(&proof).is_ok());
}

/// Equation 1163 implies equation 1378: `lemma_0004` is one rewrite with the
/// two lemmas it lists, at two occurrences. It must not be proved from other
/// equations instead.
#[test]
fn the_listed_premises_are_used_when_they_suffice() {
    let proof = std::fs::read_to_string("tests/data/proof_1163_1378.out").unwrap();
    let translation = translate(&proof, "proof.out").unwrap();
    assert!(translation.certified, "{:?}", translation.messages);
    assert!(
        !translation
            .messages
            .iter()
            .any(|m| m.contains("also needs")),
        "{:?}",
        translation.messages
    );
}
