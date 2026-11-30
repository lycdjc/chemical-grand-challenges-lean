import ElectronicModels.BiasedDimer
import ElectronicModels.HookeRadial
import Lean.Util.CollectAxioms

open Lean in
run_cmd
  let results := [
    ``ElectronicModels.Dimer.sitePotential_bias,
    ``ElectronicModels.Dimer.biased_singlet_eigenvector,
    ``ElectronicModels.Dimer.biased_ground_certificate,
    ``ElectronicModels.Dimer.biased_parametric_functional,
    ``ElectronicModels.Dimer.biased_ground_root,
    ``ElectronicModels.Dimer.biased_lowest_root,
    ``ElectronicModels.Dimer.biased_exact_example,
    ``ElectronicModels.Hooke.center_radial_ode,
    ``ElectronicModels.Hooke.relative_radial_ode,
    ``ElectronicModels.Hooke.separated_radial_equation,
    ``ElectronicModels.Hooke.relative_radial_cusp]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for result in results do
    let deps ← collectAxioms result
    let unexpected := deps.filter (fun dep => !allowed.contains dep)
    unless unexpected.isEmpty do
      throwError "{result} depends on unexpected axioms {unexpected}"
    logInfo m!"{result}  {deps}"
