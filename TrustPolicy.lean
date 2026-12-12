/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic
import TrustPolicy.Commands

/-!
# Trust policy

This file is the machine-checked form of the proof policy in `README.md`. It
contains no mathematics. Each command below fails, with an error, if the policy
is violated. The file is checked by `lake build` and by `lake test`, locally and
on GitHub on every push. The commands are defined in `TrustPolicy/Commands.lean`.

The policy has three parts.

1. **The uses of `native_decide`** (`verify_native_decide`). `native_decide`
   proves a finite statement by compiled evaluation and records the result as an
   axiom. The six results proved in this way are listed by name; for each, the
   command checks that the recorded axiom is of the form `e = true` and evaluates
   `e` again. An axiom is accepted for what it says, never for its name: a
   hand-written axiom is rejected unless it asserts the outcome of a compiled
   evaluation that this file has just repeated.
2. **The whole library** (`assert_library_axioms`). Every declaration of every
   module of `LeanAxiomatic` depends only on Lean's three standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`); in particular the library has
   no `sorry` and no axiom of its own. The only exception: declarations of the
   two modules named in the command may depend, in addition, on the six axioms
   accepted in part 1.
   The same command rejects the known ways of making compiled code differ from
   the definitions (`unsafe`, `partial`, `opaque`, `implemented_by`, `extern`,
   `init`, `csimp`), and `assert_library_imports` keeps the library's imports
   inside the library and Mathlib. The message of the command, with the numbers
   of declarations, modules and evaluations, is fixed by `#guard_msgs`: when the
   library gains or loses a declaration, the number below must be updated, and a
   check that silently did nothing fails.
3. **The named results** (`assert_axioms`). The main results are listed one by
   one with the axioms each may depend on. Part 2 already implies these lines;
   they are kept so that the claim made for each headline result can be read
   off, and so that it survives a change to part 2.

To tighten the policy for a result (for example once a computation no longer
needs `native_decide`), delete its `plus native_decide in M` clause or its entry
in part 1; when one is no longer needed, the command says so.

This file runs inside the Lean process that elaborates the library, and it is not
a defence against a library file that runs programs of its own during elaboration.
That case is excluded by two checks made outside Lean's elaborator, in CI: a scan
of the library's sources (`scripts/check_sources.py`) and a replay of the library
in Lean's kernel (`leanchecker`). "What the trust policy guarantees" in `README.md`
states what the three checks establish together, and what they assume.
-/

open LeanAxiomatic

/-! ## 1. The six `native_decide` computations -/

verify_native_decide in LeanAxiomatic.Examples.NonIrreducible:
  transposedCanonical_zero_three_apply
  isFree_transposedCanonical_zero_three
  isFree_transposedCanonical_zero_four
  codegeneracyPush_transposedCanonical
  transposedCanonical_zero_three_eq
  transposedCanonical_zero_four_eq

/-! ## 2. Every declaration of the library

Only `Examples/NonIrreducible.lean`, where the six computations are, and
`Examples/Main.lean`, which assembles the independence of the axioms from them,
may depend on `native_decide`. -/

/--
info: trust policy: checked 1069 declarations in 29 modules of LeanAxiomatic; repeated 6 evaluations
-/
#guard_msgs in
assert_library_axioms LeanAxiomatic
  plus native_decide in LeanAxiomatic.Examples.NonIrreducible LeanAxiomatic.Examples.Main

/-! The library imports only itself and Mathlib (with Lean's core library). -/

assert_library_imports LeanAxiomatic only Mathlib

/-! ## 3. The named results -/

/-! ### The main theorem: standard axioms only -/

assert_axioms main_theorem
assert_axioms main_theorem_bridge

/-! ### Peripheral results: standard axioms only -/

assert_axioms isSimplicial_of_isIrreducible
assert_axioms isSimplicial_toFamily_of_isSimplicial
assert_axioms isSimplicial_iff
assert_axioms CupIConstruction.IsIrreducible.isSimplicial

/-! ### The complex `W` (deliverable 4): standard axioms only -/

assert_axioms W.exactAt_succ
assert_axioms W.range_d_one_zero
assert_axioms W.augmentation_surjective
assert_axioms W.twist_bijective
assert_axioms W.autEquiv
assert_axioms WStructure.toCupIStructure_bijective
assert_axioms wStructureEquiv
assert_axioms CupIConstruction.isIsomorphic_iff_exists_aut

/-! ### Special cases of the canonical construction (`ss:canonical_special_cases`) -/

assert_axioms canonical_self
assert_axioms canonical_sub_diag
assert_axioms canonical_zero

/-! ### The independence of the axioms: the six computations of part 1 are allowed -/

assert_axioms independence_of_axioms
  plus native_decide in LeanAxiomatic.Examples.NonIrreducible
assert_axioms uniqueness_fails_without_each_axiom
  plus native_decide in LeanAxiomatic.Examples.NonIrreducible
