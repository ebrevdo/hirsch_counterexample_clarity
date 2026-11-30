import HirschJournal
import Lean.Util.CollectAxioms

/-! Inspect every theorem declared by the manuscript package and the complete module
import graph. This command is only used after the mathematical files have built. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let upstream := #[`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq,
    `Plausible, `Cli, `ImportGraph, `LeanSearchClient, `ProofWidgets]
  let mut checked : Nat := 0
  for path in ← (System.FilePath.mk "HirschJournal").walkDir do
    if path.extension == some "lean" then
      let moduleName := (path.withExtension "").components.foldl Name.str .anonymous
      unless env.header.moduleNames.contains moduleName do
        throwError "Manuscript source missing from the public import: {moduleName}"
  for modName in env.header.moduleNames do
    unless modName.getRoot == `HirschJournal || upstream.contains modName.getRoot do
      throwError "Imported module outside the manuscript and its pinned dependencies: {modName}"
  for (name, decl) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if !(`HirschJournal |>.isPrefixOf env.header.moduleNames[idx]!) then continue
    if let .axiomInfo _ := decl then
      throwError "Manuscript source declares an axiom {name}"
    if !decl.isTheorem then continue
    let used ← collectAxioms name
    let unexpected := used.filter (!standard.contains ·)
    unless unexpected.isEmpty do
      throwError "{name} depends on unexpected axioms {unexpected}"
    checked := checked + 1
  if checked == 0 then throwError "No manuscript theorems found"
  logInfo m!"Audited {checked} manuscript theorem declarations. All imports belong to the manuscript, Lean, or the pinned mathlib dependencies."
