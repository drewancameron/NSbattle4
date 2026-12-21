-- Run from the project root after lake build. Fail on any axiom outside the allowlist.
import ParticleExtensions
import Solution
import PosteriorInference
import Lean

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut extensions : Nat := 0
  let mut mods : NameSet := {}
  let mut extMods : NameSet := {}
  let mut used : NameSet := {}
  let mut names : NameSet := {}
  for path in ← (System.FilePath.mk ".").readDir do
    if path.path.extension == some "lean" then
      names := names.insert (.mkSimple (path.fileName.dropEnd 5).toString)
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless names.contains mod do continue
    mods := mods.insert mod
    if mod.toString.startsWith "Particle" && mod != `ParticleRecordLLN && mod != `ParticleObservableLLN then
      extensions := extensions + 1
      extMods := extMods.insert mod
    for ax in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
      used := used.insert ax
    checked := checked + 1
  logInfo m!"{checked} declarations from {mods.toList.length} local modules. Particle extensions account for {extensions} declarations from {extMods.toList.length} modules. Axioms {used.toList}"
