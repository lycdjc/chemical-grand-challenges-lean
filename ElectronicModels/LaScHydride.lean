import ElectronicModels.AllenDynes
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The original Allen–Dynes correction factors (Phys. Rev. B 12, 905, equations 34–38).
The spectral ratio is the root-mean-square phonon frequency divided by ω_log. -/

noncomputable section

namespace ElectronicModels.AllenDynes

def strongCorrection (coupling repulsion : ℝ) : ℝ :=
  let s := coupling / (2.46 * (1 + 3.8 * repulsion))
  (1 + s * Real.sqrt s) ^ (3 : ℝ)⁻¹

def shapeCorrection (coupling repulsion ratio : ℝ) : ℝ :=
  1 + (ratio - 1) * coupling ^ 2 /
    (coupling ^ 2 + (1.82 * (1 + 6.3 * repulsion) * ratio) ^ 2)

def fullTransition (logFrequency ratio coupling repulsion : ℝ) : ℝ :=
  transition (strongCorrection coupling repulsion * shapeCorrection coupling repulsion ratio *
    logFrequency) coupling repulsion

private theorem strong_lasc :
    0 ≤ strongCorrection 2.89 0.1 ∧ strongCorrection 2.89 0.1 ≤ 1.22 := by
  let s : ℝ := 2.89 / (2.46 * (1 + 3.8 * 0.1))
  have hs : 0 ≤ s := by norm_num [s]
  have hroot : Real.sqrt s ≤ 0.93 := Real.sqrt_le_iff.mpr (by norm_num [s])
  have hprod := mul_le_mul_of_nonneg_left hroot hs
  have hbase : 0 ≤ 1 + s * Real.sqrt s := by positivity
  have hpos := Real.rpow_nonneg hbase (3 : ℝ)⁻¹
  refine ⟨hpos, (pow_le_pow_iff_left₀ hpos (by norm_num) (by decide : 3 ≠ 0)).mp ?_⟩
  have hc := Real.rpow_inv_natCast_pow hbase (by decide : 3 ≠ 0)
  simp only [Nat.cast_ofNat] at hc
  rw [hc]
  dsimp only [s] at hprod ⊢
  linarith only [hprod]

private theorem shape_lasc (r : ℝ) : shapeCorrection 2.89 0.1 r ≤ 1.2 := by
  let c : ℝ := 1.82 * (1 + 6.3 * 0.1)
  have hd : 0 < (2.89 : ℝ) ^ 2 + (c * r) ^ 2 := by positivity
  have h : (r - 1) * 2.89 ^ 2 / (2.89 ^ 2 + (c * r) ^ 2) ≤ 0.2 := by
    apply (div_le_iff₀ hd).mpr
    have hsq := sq_nonneg (2 * c ^ 2 * r - 5 * 2.89 ^ 2)
    dsimp only [c] at hsq ⊢
    linarith only [hsq]
  change 1 + (r - 1) * 2.89 ^ 2 / (2.89 ^ 2 + (c * r) ^ 2) ≤ 1.2
  linarith only [h]

/-- For the reported 250 GPa parameters λ = 2.89 and ω_log = 1075 K, at μ* = 0.10,
the original interpolation is below 279 K for every spectral ratio. -/
theorem lasc_250GPa_ad_bound (ratio : ℝ) : fullTransition 1075 ratio 2.89 0.1 < 279 := by
  have hp : strongCorrection 2.89 0.1 * shapeCorrection 2.89 0.1 ratio ≤ 1.464 := by
    calc
      _ ≤ strongCorrection 2.89 0.1 * 1.2 :=
        mul_le_mul_of_nonneg_left (shape_lasc ratio) strong_lasc.1
      _ ≤ 1.464 := by linarith only [strong_lasc.2]
  apply lt_of_not_ge
  intro h
  have hscale := (threshold_iff 279 _ 2.89 0.1).mp h
  unfold requiredScale at hscale
  rw [show exponent 2.89 0.1 = 202280 / 130541 by norm_num [exponent, denominator]] at hscale
  linarith only [hscale, hp, lasc_factor_interval.1]

end ElectronicModels.AllenDynes
