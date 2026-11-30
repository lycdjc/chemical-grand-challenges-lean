import ElectronicModels.ShapeMaximum

/-! Rational certificates for the sharp 250 GPa Allen-Dynes envelope, in kelvin. -/

noncomputable section
namespace ElectronicModels.AllenDynes

private theorem strong_bracket :
    1.2131567 ≤ strongCorrection 2.89 0.1 ∧ strongCorrection 2.89 0.1 ≤ 1.213157 := by
  let s : ℝ := 2.89 / (2.46 * (1 + 3.8 * 0.1))
  have hs : 0 ≤ s := by norm_num [s]
  have hl : (0.9226602 : ℝ) ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (by norm_num [s])
  have hu : Real.sqrt s ≤ 0.922661 := Real.sqrt_le_iff.mpr (by norm_num [s])
  have hb : 0 ≤ 1 + s * Real.sqrt s := by positivity
  have hp := Real.rpow_nonneg hb (3 : ℝ)⁻¹
  have hc := Real.rpow_inv_natCast_pow hb (by decide : 3 ≠ 0)
  simp only [Nat.cast_ofNat] at hc
  change 1.2131567 ≤ (1 + s * Real.sqrt s) ^ (3 : ℝ)⁻¹ ∧
    (1 + s * Real.sqrt s) ^ (3 : ℝ)⁻¹ ≤ 1.213157
  constructor
  · apply (pow_le_pow_iff_left₀ (by norm_num) hp (by decide : 3 ≠ 0)).mp
    rw [hc]
    have h := mul_le_mul_of_nonneg_left hl hs
    dsimp only [s] at h ⊢
    linarith only [h]
  · apply (pow_le_pow_iff_left₀ hp (by norm_num) (by decide : 3 ≠ 0)).mp
    rw [hc]
    have h := mul_le_mul_of_nonneg_left hu hs
    dsimp only [s] at h ⊢
    linarith only [h]

private theorem shape_bracket :
    1.19803744 ≤ optimalRatio 2.89 0.1 / 2 ∧ optimalRatio 2.89 0.1 / 2 ≤ 1.198038 := by
  let b : ℝ := 1 + (2.89 / (1.82 * (1 + 6.3 * 0.1))) ^ 2
  have hl : (1.39607488 : ℝ) ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by norm_num [b])
  have hu : Real.sqrt b ≤ 1.396076 := Real.sqrt_le_iff.mpr (by norm_num [b])
  change 1.19803744 ≤ (1 + Real.sqrt b) / 2 ∧ (1 + Real.sqrt b) / 2 ≤ 1.198038
  constructor <;> linarith

private theorem exponential_bracket :
    4.709357 ≤ Real.exp (exponent 2.89 0.1) ∧ Real.exp (exponent 2.89 0.1) ≤ 4.7093576 := by
  let x : ℝ := 101140 / 130541
  have hx : 0 ≤ x := by norm_num [x]
  have hx' : x ≤ 1 := by norm_num [x]
  have hl := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 202280 / 130541 by norm_num) 12
  have hu := Real.exp_bound' hx hx' (n := 10) (by decide)
  have hu' : Real.exp x ≤ 2.17010542 := hu.trans (by
    norm_num [x, Finset.sum_range_succ, Nat.factorial_succ])
  have hh := mul_self_le_mul_self (Real.exp_pos x).le hu'
  rw [show exponent 2.89 0.1 = 202280 / 130541 by norm_num [exponent, denominator]]
  constructor
  · exact le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) hl
  · rw [show (202280 / 130541 : ℝ) = x + x by norm_num [x], Real.exp_add]
    linarith only [hh]

/-- At the optimal shape the prediction exceeds 276.473 K, and every ratio gives <276.474 K. -/
theorem lasc_sharp_temperature_bracket :
    276.473 < fullTransition 1075 (optimalRatio 2.89 0.1) 2.89 0.1 ∧
    ∀ r : ℝ, fullTransition 1075 r 2.89 0.1 < 276.474 := by
  obtain ⟨fL, fU⟩ := strong_bracket
  obtain ⟨gL, gU⟩ := shape_bracket
  obtain ⟨eL, eU⟩ := exponential_bracket
  have hsharp := (shapeCorrection_sharp (coupling := 2.89) (repulsion := 0.1)
    (by norm_num) (by norm_num)).2
  have hp : 0 ≤ strongCorrection 2.89 0.1 := le_trans (by norm_num) fL
  constructor
  · have hr := ((hsharp (optimalRatio 2.89 0.1)).2).2 rfl
    have hprod := mul_le_mul fL gL (by norm_num) hp
    unfold fullTransition transition
    rw [hr, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ 276.473 * 4.7093576 := mul_le_mul_of_nonneg_left eU (by norm_num)
      _ < 1.2131567 * 1.19803744 * 1075 / 1.2 := by norm_num
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hprod (by norm_num)) (by norm_num)
  · intro r
    have h := (hsharp r).1.trans gU
    have hprod := (mul_le_mul_of_nonneg_left h hp).trans
      (mul_le_mul_of_nonneg_right fU (by norm_num : (0 : ℝ) ≤ 1.198038))
    unfold fullTransition transition
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ 1.213157 * 1.198038 * 1075 / 1.2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hprod (by norm_num)) (by norm_num)
      _ < 276.474 * 4.709357 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left eL (by norm_num)

end ElectronicModels.AllenDynes
