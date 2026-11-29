import ChemicalPhase
import ElectronicModels
import Lean.Util.CollectAxioms

open Lean in
run_cmd
  let results := [
    ``ChemicalPhase.bloom_distances, ``ChemicalPhase.bloom_not_congruent,
    ``ChemicalPhase.bloom_same_intensity, ``ChemicalPhase.bloom_reference_at_minus_one,
    ``ChemicalPhase.amplitude_patterson, ``ChemicalPhase.contrast_coeff_pos,
    ``ChemicalPhase.contrast_coeff_center, ``ChemicalPhase.recoverCoefficient_correct,
    ``ChemicalPhase.two_scans_unique,
    ``ChemicalPhase.upper_semicircle_unique, ``ChemicalPhase.too_few_samples,
    ``ElectronicModels.Dimer.doubles_feasible, ``ElectronicModels.Dimer.state_cost_bound,
    ``ElectronicModels.Dimer.cost_attained, ``ElectronicModels.Dimer.least_of_cost_min,
    ``ElectronicModels.Dimer.exact_constrained_search, ``ElectronicModels.Dimer.ground_energy_from_density,
    ``ElectronicModels.Dimer.atomic_limit, ``ElectronicModels.Dimer.cost_at_center,
    ``ElectronicModels.Dimer.symmetric_functional, ``ElectronicModels.Dimer.bonding_orbital_energy,
    ``ElectronicModels.Dimer.correlated_example,
    ``ElectronicModels.AllenDynes.threshold_iff, ``ElectronicModels.AllenDynes.coupling_criterion,
    ``ElectronicModels.AllenDynes.room_temperature_iff, ``ElectronicModels.AllenDynes.certified_scale_interval,
    ``ElectronicModels.AllenDynes.lasc_factor_iff, ``ElectronicModels.AllenDynes.lasc_factor_interval,
    ``ElectronicModels.AllenDynes.lasc_250GPa_ad_bound]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for result in results do
    let deps ← collectAxioms result
    let unexpected := deps.filter (fun dep => !allowed.contains dep)
    unless unexpected.isEmpty do
      throwError "{result} depends on unexpected axioms {unexpected}"
    logInfo m!"{result}  {deps}"
