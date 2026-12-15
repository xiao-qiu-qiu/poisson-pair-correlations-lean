import PCPoisson

open Lean

set_option pp.proofs false
set_option pp.funBinderTypes true
set_option pp.fullNames true

#print PPC.pairs
#print PPC.energy
#print PPC.EnergyBound
#print PPC.CoordInj
#print PPC.Scaling
#print PPC.points
#print PPC.liftDiff
#print PPC.pairCount
#print PPC.Poisson
#print PPC.cube
#print PPC.Diverges
#print PPC.Slow
#print PPC.near
#print PPC.perturb
#check PPC.joint_positive
#check PPC.joint_poisson
#check PPC.sharp_endpoint
#check PPC.slow_diverges
#check PPC.log_above
#check PPC.log_below
#check PPC.log_transition
#check PPC.scalar_positive
#check PPC.scalar_poisson
#check PPC.scalar_threshold_lt
#check PPC.scalar_6292
#print axioms PPC.joint_positive
#print axioms PPC.joint_poisson
#print axioms PPC.sharp_endpoint
#print axioms PPC.slow_diverges
#print axioms PPC.log_above
#print axioms PPC.log_below
#print axioms PPC.log_transition
#print axioms PPC.scalar_positive
#print axioms PPC.scalar_poisson
#print axioms PPC.scalar_threshold_lt
#print axioms PPC.scalar_6292

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : NameSet := {}
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod.toString.startsWith "PC" do continue
    modules := modules + 1
    for info in data.constants do
      if let .axiomInfo _ := info then throwError "Unexpected postulate {info.name}"
      for ax in ← collectAxioms info.name do
        unless allowed.contains ax do throwError "{info.name} uses {ax}"
        found := found.insert ax
      decls := decls + 1
      if info.isTheorem then proofs := proofs + 1
    logInfo m!"Audited {mod} ({data.constants.size} declarations)"
  for ax in allowed do
    unless found.contains ax do throwError "Missing standard axiom {ax}"
  logInfo m!"{modules} modules, {decls} declarations, {proofs} theorems"
  logInfo m!"Axiom union {found.toList}"
  for name in #[``PPC.joint_positive, ``PPC.joint_poisson, ``PPC.sharp_endpoint,
      ``PPC.slow_diverges, ``PPC.log_above, ``PPC.log_below, ``PPC.log_transition,
      ``PPC.scalar_positive, ``PPC.scalar_poisson, ``PPC.scalar_threshold_lt, ``PPC.scalar_6292] do
    let some (.thmInfo info) := env.find? name | throwError "Missing theorem {name}"
    let used := info.type.getUsedConstants
    for c in used do
      let some idx := env.getModuleIdxFor? c | throwError "Unknown constant {c}"
      let mod := env.header.moduleNames[idx.toNat]!
      unless #[`Init, `Lean, `Std, `Mathlib, `Batteries, `PCDefs, `PCWindow].any
          (·.isPrefixOf mod) do
        throwError "{name} mentions {c} from {mod} in its statement"
    logInfo m!"Public type {name} ({used.size} constants): {used.toList}"
