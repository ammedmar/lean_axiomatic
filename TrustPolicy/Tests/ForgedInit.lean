/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import Lean

/-!
# A definition whose compiled value is set by an initializer, for testing the trust policy

Not part of the formalization; see `TrustPolicy/Tests/Forged.lean`, which uses it. The
definition is in a file of its own because an initializer runs only for imported modules.
-/

namespace TrustPolicy.Tests

/-- The initializer of `initFlag`. -/
def mkInitFlag : IO Bool := pure true

/-- `false` for the kernel, `true` for compiled code. -/
@[init mkInitFlag]
def initFlag : Bool := false

end TrustPolicy.Tests
