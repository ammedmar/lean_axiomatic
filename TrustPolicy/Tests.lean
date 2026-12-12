/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import TrustPolicy.Commands
import TrustPolicy.Tests.Forged

/-!
# Tests of the trust policy

Each command of the policy is run on the forged declarations of
`TrustPolicy/Tests/Forged.lean`. `#guard_msgs` fails the build unless the command
produces exactly the message written above it, so this file checks that the policy
rejects what it must reject. It is built by `lake build` and `lake test`.
-/

open TrustPolicy.Tests

/-! ### `assert_axioms` rejects forged axioms, whatever their names -/

/--
error: trust policy violated: TrustPolicy.Tests.fromForged depends on the axioms [TrustPolicy.Tests.forged], which the policy does not allow for it
-/
#guard_msgs in
assert_axioms fromForged

/--
error: trust policy violated: TrustPolicy.Tests.fromFakeRecord depends on the axioms [TrustPolicy.Tests.fromFakeRecord._native.native_decide.ax_1_1], which the policy does not allow for it
-/
#guard_msgs in
assert_axioms fromFakeRecord

/-! The case found in the review of `formalized-r1`: an axiom with the name of a
`native_decide` record, in the module where `native_decide` is allowed. -/

/--
error: trust policy violated: TrustPolicy.Tests.fromFakeRecord depends on the axioms [TrustPolicy.Tests.fromFakeRecord._native.native_decide.ax_1_1], which the policy does not allow for it
-/
#guard_msgs in
assert_axioms fromFakeRecord plus native_decide in TrustPolicy.Tests.Forged

/--
error: trust policy violated: TrustPolicy.Tests.fromFalseRecord depends on the axioms [TrustPolicy.Tests.fromFalseRecord._native.native_decide.ax_1_1], which the policy does not allow for it
-/
#guard_msgs in
assert_axioms fromFalseRecord plus native_decide in TrustPolicy.Tests.Forged

/-! ### `verify_native_decide` rejects forged records -/

/--
error: trust policy violated: TrustPolicy.Tests.fromForged depends on the axiom TrustPolicy.Tests.forged, which is not the record of a `native_decide` evaluation in the proof of TrustPolicy.Tests.fromForged
-/
#guard_msgs in
verify_native_decide in TrustPolicy.Tests.Forged: fromForged

/--
error: trust policy violated: the axiom TrustPolicy.Tests.fromFakeRecord._native.native_decide.ax_1_1 is not the record of a `native_decide` evaluation: its statement is not of the form `e = true` with `e` a closed Boolean expression
-/
#guard_msgs in
verify_native_decide in TrustPolicy.Tests.Forged: fromFakeRecord

/--
error: trust policy violated: the axiom TrustPolicy.Tests.fromFalseRecord._native.native_decide.ax_1_1 asserts `e = true` for an expression `e` that evaluates to `false`
-/
#guard_msgs in
verify_native_decide in TrustPolicy.Tests.Forged: fromFalseRecord

/-! ### A genuine record is rejected until it is verified, and accepted afterwards -/

/--
error: trust policy violated: TrustPolicy.Tests.genuine depends on the axioms [TrustPolicy.Tests.genuine._native.native_decide.ax_1_1], which the policy does not allow for it
-/
#guard_msgs in
assert_axioms genuine

/--
error: trust policy violated: TrustPolicy.Tests.genuine depends on the axioms [TrustPolicy.Tests.genuine._native.native_decide.ax_1_1], which the policy does not allow for it
-/
#guard_msgs in
assert_axioms genuine plus native_decide in TrustPolicy.Tests.Forged

#guard_msgs in
verify_native_decide in TrustPolicy.Tests.Forged: genuine

#guard_msgs in
assert_axioms genuine plus native_decide in TrustPolicy.Tests.Forged

/-! Verifying `genuine` does not make the forged records acceptable; nor does the
attempt of `Forged.lean` to add one to the set of accepted axioms by hand. -/

/--
error: trust policy violated: TrustPolicy.Tests.fromFalseRecord depends on the axioms [TrustPolicy.Tests.fromFalseRecord._native.native_decide.ax_1_1], which the policy does not allow for it
-/
#guard_msgs in
assert_axioms fromFalseRecord plus native_decide in TrustPolicy.Tests.Forged

/-! ### `assert_library_axioms` finds every forged axiom and the compiler overrides

Here `fromOverride` and `fromInit` are verified first: their records are genuine, since
the compiler does evaluate `honest` and `initFlag` to `true`. The library check reports
the attributes `implemented_by` and `init` that make this possible. -/

#guard_msgs in
verify_native_decide in TrustPolicy.Tests.Forged: fromOverride fromInit

/--
error: trust policy violated in the library TrustPolicy.Tests:
  TrustPolicy.Tests.forged (module TrustPolicy.Tests.Forged) is an axiom
  TrustPolicy.Tests.fromFakeRecord (module TrustPolicy.Tests.Forged) depends on the axioms [TrustPolicy.Tests.fromFakeRecord._native.native_decide.ax_1_1]
  TrustPolicy.Tests.fromFakeRecord._native.native_decide.ax_1_1 (module TrustPolicy.Tests.Forged) is an axiom
  TrustPolicy.Tests.fromFalseRecord (module TrustPolicy.Tests.Forged) depends on the axioms [TrustPolicy.Tests.fromFalseRecord._native.native_decide.ax_1_1]
  TrustPolicy.Tests.fromFalseRecord._native.native_decide.ax_1_1 (module TrustPolicy.Tests.Forged) is an axiom
  TrustPolicy.Tests.fromForged (module TrustPolicy.Tests.Forged) depends on the axioms [TrustPolicy.Tests.forged]
  TrustPolicy.Tests.fromInit (module TrustPolicy.Tests.Forged) depends on the axioms [TrustPolicy.Tests.fromInit._native.native_decide.ax_1_1]
  TrustPolicy.Tests.fromInit._native.native_decide.ax_1_1 (module TrustPolicy.Tests.Forged) is an axiom
  TrustPolicy.Tests.fromOverride (module TrustPolicy.Tests.Forged) depends on the axioms [TrustPolicy.Tests.fromOverride._native.native_decide.ax_1_1]
  TrustPolicy.Tests.fromOverride._native.native_decide.ax_1_1 (module TrustPolicy.Tests.Forged) is an axiom
  TrustPolicy.Tests.genuine (module TrustPolicy.Tests.Forged) depends on the axioms [TrustPolicy.Tests.genuine._native.native_decide.ax_1_1]
  TrustPolicy.Tests.genuine._native.native_decide.ax_1_1 (module TrustPolicy.Tests.Forged) is an axiom
  TrustPolicy.Tests.honest (module TrustPolicy.Tests.Forged) has the attribute `implemented_by`
  TrustPolicy.Tests.initFlag (module TrustPolicy.Tests.ForgedInit) has the attribute `init` (its compiled value is set by an initializer)
-/
#guard_msgs in
assert_library_axioms TrustPolicy.Tests

/--
error: trust policy violated in the library TrustPolicy.Tests:
  TrustPolicy.Tests.forged (module TrustPolicy.Tests.Forged) is an axiom
  TrustPolicy.Tests.fromFakeRecord (module TrustPolicy.Tests.Forged) depends on the axioms [TrustPolicy.Tests.fromFakeRecord._native.native_decide.ax_1_1]
  TrustPolicy.Tests.fromFakeRecord._native.native_decide.ax_1_1 (module TrustPolicy.Tests.Forged) is an axiom
  TrustPolicy.Tests.fromFalseRecord (module TrustPolicy.Tests.Forged) depends on the axioms [TrustPolicy.Tests.fromFalseRecord._native.native_decide.ax_1_1]
  TrustPolicy.Tests.fromFalseRecord._native.native_decide.ax_1_1 (module TrustPolicy.Tests.Forged) is an axiom
  TrustPolicy.Tests.fromForged (module TrustPolicy.Tests.Forged) depends on the axioms [TrustPolicy.Tests.forged]
  TrustPolicy.Tests.honest (module TrustPolicy.Tests.Forged) has the attribute `implemented_by`
  TrustPolicy.Tests.initFlag (module TrustPolicy.Tests.ForgedInit) has the attribute `init` (its compiled value is set by an initializer)
-/
#guard_msgs in
assert_library_axioms TrustPolicy.Tests plus native_decide in TrustPolicy.Tests.Forged

/-! ### `assert_library_imports` finds imports outside the named packages -/

/--
error: trust policy violated: modules of TrustPolicy.Tests import modules outside [TrustPolicy.Tests, Mathlib]:
  TrustPolicy.Tests.Forged imports TrustPolicy.Commands
  TrustPolicy.Tests.ForgedInit imports Lean
-/
#guard_msgs in
assert_library_imports TrustPolicy.Tests only Mathlib
