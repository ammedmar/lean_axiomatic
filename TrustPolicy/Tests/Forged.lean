/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import Mathlib.Tactic.Linter.DeprecatedSyntaxLinter
import TrustPolicy.Commands
import TrustPolicy.Tests.ForgedInit

/-!
# Forged axioms, for testing the trust policy

This file is **not** part of the formalization: no module of `LeanAxiomatic`
imports it, and it is not imported by `TrustPolicy.lean`. It declares axioms and
"theorems" that the trust policy must reject, and one genuine use of
`native_decide` that it must accept. `TrustPolicy/Tests.lean` runs the commands of
the policy on them and checks the outcome.

Every statement proved from a forged axiom below is false.
-/

namespace TrustPolicy.Tests

/-! ### An axiom under an ordinary name -/

/-- A forged axiom. -/
axiom forged : False

/-- A false statement "proved" from `forged`. -/
theorem fromForged : (1 : Nat) = 2 := forged.elim

/-! ### An axiom with the name of a `native_decide` record

`native_decide` in the proof of a theorem `T` records its evaluation as an axiom
`T._native.native_decide.ax_1_1`. Nothing prevents writing an axiom with such a name
by hand. -/

/-- A forged axiom with the name of a `native_decide` record: its statement is not
of the form `e = true`. -/
axiom fromFakeRecord._native.native_decide.ax_1_1 : False

/-- A false statement "proved" from the forged record above. -/
theorem fromFakeRecord : (1 : Nat) = 2 :=
  fromFakeRecord._native.native_decide.ax_1_1.elim

/-- A forged axiom with the name and the form of a `native_decide` record, for an
expression that evaluates to `false`. -/
axiom fromFalseRecord._native.native_decide.ax_1_1 : decide ((1 : Nat) = 2) = true

/-- A false statement "proved" from the forged record above. -/
theorem fromFalseRecord : (1 : Nat) = 2 :=
  of_decide_eq_true fromFalseRecord._native.native_decide.ax_1_1

/-! ### A genuine use of `native_decide` -/

set_option linter.style.native false in
/-- A true statement proved by `native_decide`. -/
theorem genuine : (2 : Nat) ^ 10 = 1024 := by
  native_decide

/-! ### Compiled code that differs from the definition

`implemented_by` tells the compiler to run other code than the definition. A genuine
`native_decide` then "proves" a false statement, so the policy forbids the attribute
in the library. -/

/-- The value the compiler will use for `honest`. -/
def lie : Bool := true

/-- `false` for the kernel, `true` for the compiler. -/
@[implemented_by lie]
def honest : Bool := false

set_option linter.style.native false in
/-- A false statement proved by a genuine `native_decide`. -/
theorem fromOverride : honest = true := by
  native_decide

/-! ### A compiled value set by an initializer

`@[init f]` replaces the compiled value of a definition by the result of running `f`.
`initFlag` (in `TrustPolicy/Tests/ForgedInit.lean`) is `false` for the kernel and `true`
for compiled code, so a genuine `native_decide` "proves" a false statement. This is the
case found in the review of the `formalized-r2` candidate. -/

set_option linter.style.native false in
/-- A false statement proved by a genuine `native_decide`. -/
theorem fromInit : initFlag = true := by
  native_decide

/-! ### Declaring an axiom accepted without evaluating it

The policy keeps the set of accepted axioms in the environment. This file adds a forged
record to that set by hand. The set is not inherited by the files that import this one,
so the policy file still rejects the axiom. -/

open Lean Elab Command in
run_cmd modifyEnv fun env =>
  TrustPolicy.verifiedNativeAxioms.addEntry env ``fromFalseRecord._native.native_decide.ax_1_1

end TrustPolicy.Tests
