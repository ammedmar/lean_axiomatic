/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import Lean

/-!
# The commands of the trust policy

This file defines the commands used in `TrustPolicy.lean`. It contains no
mathematics and states no policy: the policy is the list of command lines in
`TrustPolicy.lean`.

* `verify_native_decide in M: l₁ … lₖ` checks the uses of `native_decide` in the
  module `M`. Each `lᵢ` must be a result of `M` whose only non-standard axiom is
  the record of one `native_decide` evaluation, and the command **evaluates the
  recorded statement again** with Lean's compiler. An axiom is accepted for what
  it says, not for its name: see `verifyNativeAxiom`.
* `assert_axioms T` fails unless `T` depends only on the three standard axioms;
  `assert_axioms T plus native_decide in M` also allows the axioms accepted by
  `verify_native_decide in M` in the same file.
* `assert_library_axioms L` applies the same check to **every** declaration of
  every module `L` or `L.…`, and rejects the declarations and attributes known
  to make compiled code differ from the definitions (see `compilerOverride?`).
* `assert_library_imports L only P₁ … Pₖ` fails unless every module of `L`
  imports only modules of `L` and of the packages `P₁, …, Pₖ`.

## Why re-evaluation

`native_decide` proves a decidable statement `p` by compiling and running the
decision procedure; when the result is `true` it adds an axiom
`T._native.native_decide.ax_i_j : decide p = true` and uses it. Lean keeps no
trace of who added an axiom, and anyone can write `axiom` with a name of that
shape. The policy therefore ignores where an axiom comes from and checks instead
that it is of the form `e = true` for a closed Boolean expression `e` whose
compiled evaluation, repeated here, gives `true`. Such an axiom asserts exactly
what `native_decide` would assert.

## What these commands cannot do

These commands are Lean programs, run by the same Lean process that elaborates
the library. They give no protection against a library file that itself runs
programs at elaboration time (a `macro`, `elab` or `run_cmd`, an `initialize`,
an option such as `debug.skipKernelTC`): such a file can redefine these
commands or add declarations the kernel never checked. They also cannot prove
that compiled code agrees with the definitions: the list in `compilerOverride?`
contains the mechanisms known to the authors and is not claimed to be complete.
Both gaps are covered outside this file, by a scan of the library's sources and
by an independent replay of the library in Lean's kernel (`leanchecker`), run in
CI; see "What the trust policy guarantees" in `README.md`.
-/

open Lean Elab Command Meta

namespace TrustPolicy

/-- The axioms of Lean's standard classical logic, allowed everywhere. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The module in which the constant `c` is declared, if it is imported. -/
def moduleOf? (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind fun idx => env.header.moduleNames[idx.toNat]?

/-- The axioms accepted so far by `verify_native_decide` **in the current file**.
Nothing is inherited from imported modules, so an axiom counts as accepted only if
the file that relies on it has repeated its evaluation. -/
initialize verifiedNativeAxioms : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := NameSet.insert
    addImportedFn := fun _ => {}
  }

/-- Whether `ax` has been accepted by `verify_native_decide in M`. -/
def isVerifiedNativeIn (env : Environment) (M : Name) (ax : Name) : Bool :=
  (verifiedNativeAxioms.getState env).contains ax && moduleOf? env ax == some M

/-- If the constant is an axiom without universe parameters whose statement is
`e = true` for a closed `e : Bool`, the expression `e`. Every axiom added by
`native_decide` has this form. -/
def nativeStatement? (info : ConstantInfo) : Option Expr := do
  let .axiomInfo v := info | none
  guard v.levelParams.isEmpty
  let (type, e, rhs) ← v.type.eq?
  guard (type.isConstOf ``Bool && rhs.isConstOf ``Bool.true)
  guard (!e.hasLooseBVars && !e.hasFVar && !e.hasMVar)
  return e

/-- Checks that the axiom `ax` says what a use of `native_decide` says: its
statement is `e = true` for a closed Boolean `e`, and compiling and running `e`
now gives `true`. The evaluation is the one `native_decide` performs
(`Lean.Meta.nativeEqTrue`); nothing it declares is kept. -/
def verifyNativeAxiom (ref : Syntax) (ax : Name) : CommandElabM Unit := do
  let some info := (← getEnv).find? ax
    | throwErrorAt ref "trust policy: unknown constant {ax}"
  let some e := nativeStatement? info
    | throwErrorAt ref "trust policy violated: the axiom {ax} is not the record of a \
        `native_decide` evaluation: its statement is not of the form `e = true` with \
        `e` a closed Boolean expression"
  let result ← liftTermElabM <| withoutModifyingEnv <| nativeEqTrue `native_decide e
  match result with
  | .success _ => pure ()
  | .notTrue =>
    throwErrorAt ref "trust policy violated: the axiom {ax} asserts `e = true` for an \
      expression `e` that evaluates to `false`"

/-- `verify_native_decide in M: l₁ … lₖ` declares that the results `l₁, …, lₖ` of
the module `M` are proved by `native_decide`, and checks it: each `lᵢ` is declared
in `M`; besides the three standard axioms it depends on exactly one axiom, declared
in `M` under a name beginning with the name of `lᵢ`; and that axiom asserts
`e = true` for a closed Boolean expression `e` which evaluates to `true` when
compiled and run again by this command. The axioms that pass are the ones
`plus native_decide in M` allows. -/
syntax (name := verifyNativeDecide)
  "verify_native_decide " "in " ident ":" (ppSpace ident)+ : command

@[command_elab verifyNativeDecide, inherit_doc verifyNativeDecide]
def elabVerifyNativeDecide : CommandElab
  | `(verify_native_decide in $m:ident : $decls:ident*) => do
    let M := m.getId
    unless (← getEnv).header.moduleNames.contains M do
      throwErrorAt m "trust policy: there is no imported module {M}"
    for decl in decls do
      let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
      let env ← getEnv
      unless moduleOf? env declName == some M do
        throwErrorAt decl "trust policy: {declName} is not declared in the module {M}"
      let axioms ← liftCoreM <| collectAxioms declName
      let extra := axioms.filter fun ax => !standardAxioms.contains ax
      match extra.toList with
      | [] =>
        throwErrorAt decl "trust policy: {declName} does not depend on `native_decide`; \
          remove it from this list"
      | [ax] =>
        unless declName.isPrefixOf ax && moduleOf? env ax == some M do
          throwErrorAt decl "trust policy violated: {declName} depends on the axiom {ax}, \
            which is not the record of a `native_decide` evaluation in the proof of \
            {declName}"
        verifyNativeAxiom decl ax
        modifyEnv (verifiedNativeAxioms.addEntry · ax)
      | _ =>
        throwErrorAt decl "trust policy violated: {declName} depends on more than one \
          non-standard axiom: {extra.toList}"
  | _ => throwUnsupportedSyntax

/-- The axioms on which `declName` depends that are neither standard nor, when a
module `M?` is given, accepted by `verify_native_decide in M?`. -/
def forbiddenAxioms (declName : Name) (M? : Option Name) : CoreM (Array Name) := do
  let env ← getEnv
  let axioms ← collectAxioms declName
  return axioms.filter fun ax =>
    !standardAxioms.contains ax && !(M?.any fun M => isVerifiedNativeIn env M ax)

/-- `assert_axioms T` fails unless the declaration `T` depends only on
`propext`, `Classical.choice` and `Quot.sound`.

`assert_axioms T plus native_decide in M` also allows the axioms that
`verify_native_decide in M` has accepted. -/
syntax (name := assertAxioms)
  "assert_axioms " ident (" plus " &"native_decide" " in " ident)? : command

/-- The check behind `assert_axioms`: `decl` is the syntax naming the result and
`allowed?` the optional syntax naming the module whose `native_decide` axioms are allowed. -/
def assertAxiomsCore (decl : Ident) (allowed? : Option Ident) : CommandElabM Unit := do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  let env ← getEnv
  if let some m := allowed? then
    unless env.header.moduleNames.contains m.getId do
      throwErrorAt m "trust policy: there is no imported module {m.getId}"
  let forbidden ← liftCoreM <| forbiddenAxioms declName (allowed?.map (·.getId))
  unless forbidden.isEmpty do
    throwErrorAt decl "trust policy violated: {declName} depends on the axioms \
      {forbidden.toList}, which the policy does not allow for it"
  if let some m := allowed? then
    if (← liftCoreM <| forbiddenAxioms declName none).isEmpty then
      logInfoAt m m!"{declName} no longer depends on native_decide in {m.getId}: \
        the clause `plus native_decide in {m.getId}` can be removed"

@[command_elab assertAxioms, inherit_doc assertAxioms]
def elabAssertAxioms : CommandElab
  | `(assert_axioms $decl:ident) => assertAxiomsCore decl none
  | `(assert_axioms $decl:ident plus native_decide in $m:ident) => assertAxiomsCore decl (some m)
  | _ => throwUnsupportedSyntax

/-- The reason, if any, why the declaration `c` could make compiled code differ
from the definitions the kernel sees. The cases are the mechanisms known to the
authors: `unsafe` and `partial` definitions, `opaque` constants (the kernel does not
see their values), and the attributes `implemented_by`, `extern` and `init`
(`initialize`), which make the compiler run other code than the definition. The list
is not claimed to be complete. -/
def compilerOverride? (env : Environment) (c : Name) (info : ConstantInfo) : Option String :=
  if info.isUnsafe then some "is `unsafe`"
  else if info.isPartial then some "is `partial`"
  else if info matches .opaqueInfo _ then some "is `opaque`"
  else if (Compiler.getImplementedBy? env c).isSome then some "has the attribute `implemented_by`"
  else if isExtern env c then some "has the attribute `extern`"
  else if (getInitFnNameFor? env c).isSome || (getBuiltinInitFnNameFor? env c).isSome
      || isIOUnitInitFn env c || isIOUnitBuiltinInitFn env c then
    some "has the attribute `init` (its compiled value is set by an initializer)"
  else none

/-- `assert_library_axioms L` checks every declaration of every imported module
named `L` or `L.…`, including the auxiliary declarations Lean generates:

* it depends only on `propext`, `Classical.choice` and `Quot.sound`;
* it is not `unsafe`, `partial` or `opaque` and carries no `implemented_by`,
  `extern` or `init` attribute, and no `csimp` lemma of the library replaces a
  definition for the compiler. These are the known ways of making the code that
  `native_decide` runs differ from the library's definitions.

`assert_library_axioms L plus native_decide in M₁ … Mₖ` allows the declarations of
the modules `M₁, …, Mₖ`, and only those, to depend in addition on the axioms
accepted by `verify_native_decide in M₁`. In particular no declaration of the
library outside `M₁, …, Mₖ` depends on `native_decide`, and the library contains
no axiom other than the accepted ones. -/
syntax (name := assertLibraryAxioms)
  "assert_library_axioms " ident (" plus " &"native_decide" " in " (ppSpace ident)+)? : command

/-- The check behind `assert_library_axioms`. -/
def assertLibraryAxiomsCore (lib : Ident) (native : Array Ident) : CommandElabM Unit := do
  let env ← getEnv
  let L := lib.getId
  for m in native do
    unless L.isPrefixOf m.getId && env.header.moduleNames.contains m.getId do
      throwErrorAt m "trust policy: there is no imported module {m.getId} in {L}"
  let nativeModules := native.map (·.getId)
  let nativeSource? := nativeModules[0]?
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut violations : Array (Name × MessageData) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let M := env.header.moduleNames[i]
    unless L.isPrefixOf M do continue
    modules := modules + 1
    let allowed? := if nativeModules.contains M then nativeSource? else none
    let some data := env.header.moduleData[i]? | continue
    for c in data.constNames do
      let some info := env.find? c | continue
      declarations := declarations + 1
      let forbidden ← liftCoreM <| forbiddenAxioms c allowed?
      if info.isAxiom && forbidden.contains c then
        violations := violations.push (c, m!"{c} (module {M}) is an axiom")
      else unless forbidden.isEmpty do
        violations := violations.push
          (c, m!"{c} (module {M}) depends on the axioms {forbidden.toList}")
      if let some reason := compilerOverride? env c info then
        violations := violations.push (c, m!"{c} (module {M}) {reason}")
  for (_, entry) in (Compiler.CSimp.ext.getState env).map do
    if (moduleOf? env entry.thmName).any L.isPrefixOf then
      violations := violations.push
        (entry.thmName, m!"{entry.thmName} is a `csimp` lemma: it replaces \
          {entry.fromDeclName} by {entry.toDeclName} in compiled code")
  if modules == 0 then
    throwErrorAt lib "trust policy: there is no imported module {L}"
  unless violations.isEmpty do
    -- sorted by name, so that the message does not depend on the order of the search
    let sorted := violations.qsort fun a b => a.1.toString < b.1.toString
    throwErrorAt lib "trust policy violated in the library {L}:{indentD (MessageData.joinSep
      (sorted.toList.map (·.2)) Format.line)}"
  let accepted : Nat := (verifiedNativeAxioms.getState env).size
  logInfoAt lib m!"trust policy: checked {declarations} declarations in {modules} modules \
    of {L}; repeated {accepted} evaluations"

@[command_elab assertLibraryAxioms, inherit_doc assertLibraryAxioms]
def elabAssertLibraryAxioms : CommandElab
  | `(assert_library_axioms $lib:ident) => assertLibraryAxiomsCore lib #[]
  | `(assert_library_axioms $lib:ident plus native_decide in $ms:ident*) =>
    assertLibraryAxiomsCore lib ms
  | _ => throwUnsupportedSyntax

/-- `assert_library_imports L only P₁ … Pₖ` fails unless every module named `L` or
`L.…` imports, directly, only modules of `L` and modules of the packages
`P₁, …, Pₖ` (modules named `Pᵢ` or `Pᵢ.…`), besides Lean's core library `Init`, which
every file imports. `assert_library_axioms L` inspects the
modules of `L` only; this command keeps anything the library uses that is not in
`L` inside the named packages. -/
syntax (name := assertLibraryImports)
  "assert_library_imports " ident &" only" (ppSpace ident)+ : command

@[command_elab assertLibraryImports, inherit_doc assertLibraryImports]
def elabAssertLibraryImports : CommandElab
  | `(assert_library_imports $lib:ident only $pkgs:ident*) => do
    let env ← getEnv
    let L := lib.getId
    let allowed := #[L] ++ pkgs.map (·.getId)
    let mut modules : Nat := 0
    let mut violations : Array String := #[]
    for h : i in [0:env.header.moduleNames.size] do
      let M := env.header.moduleNames[i]
      unless L.isPrefixOf M do continue
      modules := modules + 1
      let some data := env.header.moduleData[i]? | continue
      for imp in data.imports do
        -- every Lean file imports `Init`, Lean's core library, implicitly
        unless imp.module == `Init || allowed.any (·.isPrefixOf imp.module) do
          let violation := s!"{M} imports {imp.module}"
          unless violations.contains violation do violations := violations.push violation
    if modules == 0 then
      throwErrorAt lib "trust policy: there is no imported module {L}"
    unless violations.isEmpty do
      let sorted := violations.qsort (· < ·)
      throwErrorAt lib "trust policy violated: modules of {L} import modules outside \
        {allowed.toList}:{indentD (MessageData.joinSep (sorted.toList.map toMessageData)
        Format.line)}"
  | _ => throwUnsupportedSyntax

end TrustPolicy
