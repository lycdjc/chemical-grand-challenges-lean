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
    ``ElectronicModels.AllenDynes.lasc_250GPa_ad_bound,
    ``ChemicalPhase.midpointAngle_mem_Ioo,
    ``ChemicalPhase.midpointAngle_strictMono,
    ``ChemicalPhase.midpoint_cos_sum_zero,
    ``ChemicalPhase.midpoint_gram,
    ``ChemicalPhase.midpointNode_upper,
    ``ChemicalPhase.midpointNode_injOn,
    ``ChemicalPhase.midpoint_amplitude_re,
    ``ChemicalPhase.midpoint_error_identity,
    ``ChemicalPhase.midpoint_reading_error,
    ``ChemicalPhase.midpoint_noise_bound,
    ``ChemicalPhase.midpoint_exact,
    ``ChemicalPhase.midpoint_error_le_gain,
    ``ChemicalPhase.midpointGain_le_sqrt_two,
    ``ChemicalPhase.midpoint_positive_error,
    ``ChemicalPhase.two_site_midpoint_minimax,
    ``ElectronicModels.Dimer.noninteracting_cost_at_witness,
    ``ElectronicModels.Dimer.noninteracting_least,
    ``ElectronicModels.Dimer.noninteracting_functional,
    ``ElectronicModels.Dimer.repulsion_shift_bounds,
    ``ElectronicModels.AllenDynes.shapeCorrection_sharp,
    ``ElectronicModels.AllenDynes.fullTransition_sharp,
    ``ElectronicModels.AllenDynes.lasc_sharp_temperature_bracket,
    ``ChemicalPhase.midpointGain_attained,
    ``ChemicalPhase.midpointGain_attained_nonnegative,
    ``ChemicalPhase.midpoint_coordinate_minimax,
    ``ElectronicModels.AllenDynes.fullTransition_peak_mono,
    ``ElectronicModels.AllenDynes.lasc_279_parameter_box,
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
