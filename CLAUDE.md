# Instructions for Claude Code in this repository

## Purpose

This repository formalizes, in Lean 4 with Mathlib, the paper *An axiomatic
characterization of Steenrod's cup-i products* by the repository owner, a
research mathematician in algebraic topology who is new to Lean. The goal is a
complete, machine-checked certificate of the paper's main theorem that the
owner can learn from by reading it alongside the paper. Readability of the
formalization is therefore a requirement, not a nicety.

## Sources

- `paper/`: the LaTeX source of the paper (`axiomatic.tex`, sections in
  `paper/sec/`). Read-only: never edit anything in `paper/`. It is excluded
  from git on purpose.
- `paper/python/claude_checks/`: an executable Python model of the paper's
  constructions (`cupi.py` is the core). Useful for checking conventions on
  small cases. Note: its `is_free` is weaker than the paper's freeness; use
  the strict version (see `FORMALIZATION_PLAN.md`).
- `FORMALIZATION_PLAN.md`: design decisions and milestones. Follow it unless
  there is a concrete reason not to; record any deviation in the plan.
- `LEDGER.md`: the progress ledger linking each paper result to its Lean
  declaration and status. Keep it current with every change.

## Build

- Run `lake build` from this folder. It must succeed before every commit.
- Lean and Mathlib are pinned to v4.34.1. Dependencies live in the shared
  folder `../.lean-packages`, used by other projects too. Never change the
  pin, never run `lake update`, and never modify `../.lean-packages`
  without asking the owner first.

## Proof policy

- No `axiom` declarations and no `native_decide`.
- `sorry` is allowed only for statements marked **stated** in `LEDGER.md`.
- Every theorem marked **proved** in the ledger is checked with
  `#print axioms` and depends only on `propext`, `Classical.choice`,
  `Quot.sound`.
- The style linters are enabled in `lakefile.toml`; fix their warnings rather
  than disabling them.

## Structure and readability

- `LeanAxiomatic/Main.lean` is the trusted statement file: it contains only
  the definitions needed to state the main theorem and the theorem itself,
  with docstrings explaining each definition in the paper's language. It must
  stay short enough to be audited against the paper by a mathematician.
  Everything else lives in supporting files.
- Organize supporting files by the paper's sections (for example
  `Freeness.lean`, `Irreducible.lean`, `Existence.lean`, `Proof.lean`).
- Every declaration corresponding to a paper result has a docstring citing
  the paper's label (for example `l:freeness`, `c:free_zero`).
- Prefer structured proofs: name intermediate facts with `have` statements
  that correspond to sentences of the paper's proof. Avoid long opaque
  automation chains; when automation closes a nontrivial goal, add a short
  comment saying what mathematical fact it uses.
- Keep individual proofs short; extract lemmas rather than writing proofs of
  hundreds of lines.
- Watch for conventions that differ between the paper and Lean: natural
  number subtraction (`0 - 1 = 0`), zero-based versus one-based indexing,
  and the requirement that the twist ε depends on i but not on n.

## Workflow

1. **Statements first.** Before writing proofs, write all definitions and
   the statements of all lemmas (with `sorry`), make `lake build` pass, and
   stop for the owner to review `Main.lean` against the paper. Do not start
   proofs until the owner approves the statements.
2. **Then proofs**, bottom-up following the paper, one lemma or small group
   of lemmas per commit, updating `LEDGER.md` each time.
3. If a statement turns out to be false or mis-stated, stop and explain the
   problem rather than silently changing the statement.

## Git

- Small, focused commits with descriptive messages, each with a passing
  build.
- **Repository policy: commit messages must not contain AI-attribution
  trailers** (no `Co-Authored-By`, no session links, no "Generated with"
  lines).
- Commit locally; push only when the owner asks.
