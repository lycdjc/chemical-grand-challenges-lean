import ElectronicModels.ShapeMaximum

/-! The maximum of the original interpolation on a parameter box is attained
at its largest logarithmic frequency, largest coupling and smallest repulsion,
assuming positive McMillan denominators throughout the comparison. -/

noncomputable section

namespace ElectronicModels.AllenDynes

/-- A parameter comparison for the spectral maximum. Both parameter sets are
in the positive-denominator domain of the interpolation. -/
theorem fullTransition_peak_mono {T T' l l' m m' : ℝ}
    (hT : 0 ≤ T) (hTT : T ≤ T') (hl : 0 < l) (hll : l ≤ l')
    (hm' : 0 ≤ m') (hmm : m' ≤ m)
    (hd : 0 < denominator l m) (hd' : 0 < denominator l' m') :
    fullTransition T (optimalRatio l m) l m ≤
      fullTransition T' (optimalRatio l' m') l' m' := by
  have hm : 0 ≤ m := hm'.trans hmm
  have hl' : 0 < l' := hl.trans_le hll
  have hratio (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
      l / (a * (1 + b * m)) ≤ l' / (a * (1 + b * m')) := by
    have hden : 0 < a * (1 + b * m') := by positivity
    exact (div_le_div_of_nonneg_left hl.le hden (by gcongr)).trans
      (div_le_div_of_nonneg_right hll hden.le)
  have hs := hratio 2.46 3.8 (by norm_num) (by norm_num)
  have hf : strongCorrection l m ≤ strongCorrection l' m' := by
    unfold strongCorrection
    apply Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    exact add_le_add_left (mul_le_mul hs (Real.sqrt_le_sqrt hs)
      (Real.sqrt_nonneg _) (by positivity)) _
  have hc := hratio 1.82 6.3 (by norm_num) (by norm_num)
  have ha : optimalRatio l m ≤ optimalRatio l' m' := by
    unfold optimalRatio
    gcongr
  have hexp : exponent l' m' ≤ exponent l m := by
    unfold exponent
    apply (div_le_div_iff₀ hd' hd).mpr
    unfold denominator
    have h1 : 0 ≤ (l' - l) * (1 + 0.38 * m) :=
      mul_nonneg (sub_nonneg.mpr hll) (by positivity)
    have h2 : 0 ≤ (1 + l) * (m - m') * (1 + 0.62 * l') :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hmm)) (by positivity)
    linarith only [show
      (1.04 * (1 + l) * (l' - m' * (1 + 0.62 * l')) -
       1.04 * (1 + l') * (l - m * (1 + 0.62 * l))) =
       1.04 * ((l' - l) * (1 + 0.38 * m) + (1 + l) * (m - m') * (1 + 0.62 * l')) by ring,
      h1, h2]
  have he := Real.exp_le_exp.mpr (neg_le_neg hexp)
  have hf0 : 0 ≤ strongCorrection l m := by unfold strongCorrection; positivity
  have hf0' : 0 ≤ strongCorrection l' m' := hf0.trans hf
  have ha0 : 0 ≤ optimalRatio l m := (by norm_num : (0 : ℝ) ≤ 1).trans (shapeCorrection_sharp hl hm).1
  have ha0' : 0 ≤ optimalRatio l' m' := le_trans (by norm_num : (0 : ℝ) ≤ 1)
    (shapeCorrection_sharp hl' hm').1
  have hT' : 0 ≤ T' := hT.trans hTT
  have hshape := ((shapeCorrection_sharp hl hm).2 (optimalRatio l m)).2.mpr rfl
  have hshape' := ((shapeCorrection_sharp hl' hm').2 (optimalRatio l' m')).2.mpr rfl
  unfold fullTransition transition
  rw [hshape, hshape']
  gcongr

private theorem corner_below_279 :
    fullTransition 1077 (optimalRatio 2.90 0.099) 2.90 0.099 < 279 := by
  let s : ℝ := 2.90 / (2.46 * (1 + 3.8 * 0.099))
  have hs : 0 ≤ s := by norm_num [s]
  have hu : Real.sqrt s ≤ 0.92554 := Real.sqrt_le_iff.mpr (by norm_num [s])
  have hb : 0 ≤ 1 + s * Real.sqrt s := by positivity
  have hp := Real.rpow_nonneg hb (3 : ℝ)⁻¹
  have hc := Real.rpow_inv_natCast_pow hb (by decide : 3 ≠ 0)
  simp only [Nat.cast_ofNat] at hc
  have hf : strongCorrection 2.90 0.099 ≤ 1.2149 := by
    change (1 + s * Real.sqrt s) ^ (3 : ℝ)⁻¹ ≤ 1.2149
    apply (pow_le_pow_iff_left₀ hp (by norm_num) (by decide : 3 ≠ 0)).mp
    rw [hc]
    have h := mul_le_mul_of_nonneg_left hu hs
    dsimp only [s] at h ⊢
    linarith only [h]
  have hg : optimalRatio 2.90 0.099 / 2 ≤ 1.2006 := by
    have h : Real.sqrt (1 + (2.90 / (1.82 * (1 + 6.3 * 0.099))) ^ 2) ≤ 1.4012 :=
      Real.sqrt_le_iff.mpr (by norm_num)
    unfold optimalRatio
    linarith
  have he : (4.694 : ℝ) ≤ Real.exp (exponent 2.90 0.099) := by
    rw [show exponent 2.90 0.099 = 2028000 / 1311499 by norm_num [exponent, denominator]]
    apply le_trans _ (Real.sum_le_exp_of_nonneg
      (show (0 : ℝ) ≤ 2028000 / 1311499 by norm_num) 9)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hshape := ((shapeCorrection_sharp (coupling := 2.90) (repulsion := 0.099)
    (by norm_num) (by norm_num)).2 (optimalRatio 2.90 0.099)).2.mpr rfl
  have hprod := (mul_le_mul_of_nonneg_left hg (show 0 ≤ strongCorrection 2.90 0.099 from hp)).trans
    (mul_le_mul_of_nonneg_right hf (by norm_num : (0 : ℝ) ≤ 1.2006))
  unfold fullTransition transition
  rw [hshape, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ 1.2149 * 1.2006 * 1077 / 1.2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hprod (by norm_num)) (by norm_num)
    _ < 279 * 4.694 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by norm_num)

/-- Simultaneous perturbations around the 250 GPa inputs preserve the 279 K
bound throughout this explicit box. Temperatures are in kelvin. -/
theorem lasc_279_parameter_box {T l m : ℝ}
    (hT : T ∈ Set.Icc 1073 1077) (hl : l ∈ Set.Icc 2.88 2.90)
    (hm : m ∈ Set.Icc 0.099 0.101) (r : ℝ) :
    fullTransition T r l m < 279 := by
  have hTp : 0 < T := lt_of_lt_of_le (by norm_num) hT.1
  have hlp : 0 < l := lt_of_lt_of_le (by norm_num) hl.1
  have hm0 : 0 ≤ m := le_trans (by norm_num) hm.1
  have hd : 0 < denominator l m := by
    have h := mul_le_mul (c := 1 + 0.62 * l) (d := 1 + 0.62 * 2.90)
      hm.2 (by gcongr; exact hl.2) (by positivity) (by norm_num)
    unfold denominator
    linarith only [h, hl.1]
  exact ((fullTransition_sharp hTp hlp hm0 r).1.trans
    (fullTransition_peak_mono hTp.le hT.2 hlp hl.2 (by norm_num) hm.1 hd
      (by norm_num [denominator]))).trans_lt corner_below_279

end ElectronicModels.AllenDynes
