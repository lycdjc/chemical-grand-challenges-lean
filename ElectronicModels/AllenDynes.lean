import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Algebraic screening criteria inside the empirical Allen–Dynes interpolation.
All temperatures are in kelvin. The supplied scale includes f₁ and f₂, which can
themselves depend on the coupling, Coulomb pseudopotential and phonon spectrum. -/

noncomputable section

namespace ElectronicModels.AllenDynes

def denominator (coupling repulsion : ℝ) : ℝ :=
  coupling - repulsion * (1 + 0.62 * coupling)

def exponent (coupling repulsion : ℝ) : ℝ :=
  1.04 * (1 + coupling) / denominator coupling repulsion

def transition (scale coupling repulsion : ℝ) : ℝ :=
  scale / 1.2 * Real.exp (-(exponent coupling repulsion))

def requiredScale (target coupling repulsion : ℝ) : ℝ :=
  1.2 * target * Real.exp (exponent coupling repulsion)

/-- Exact inverse in the effective phonon scale. Physical use presupposes positive denominator. -/
theorem threshold_iff (target scale coupling repulsion : ℝ) :
    target ≤ transition scale coupling repulsion ↔
      requiredScale target coupling repulsion ≤ scale := by
  unfold transition requiredScale
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
    le_div_iff₀ (by norm_num : (0 : ℝ) < 1.2)]
  constructor <;> intro h <;> linarith only [h]

/-- A test linear in λ once the effective scale and μ* have been supplied. -/
theorem coupling_criterion {target scale coupling repulsion : ℝ}
    (ht : 0 < target) (hs : 0 < scale) (hd : 0 < denominator coupling repulsion) :
    target ≤ transition scale coupling repulsion ↔
      1.04 + repulsion * Real.log (scale / (1.2 * target)) ≤
        coupling * ((1 - 0.62 * repulsion) * Real.log (scale / (1.2 * target)) - 1.04) := by
  have hp : 0 < 1.2 * target := by positivity
  have hr := div_pos hs hp
  rw [threshold_iff]
  unfold requiredScale
  rw [mul_comm (1.2 * target), ← le_div_iff₀ hp, ← Real.le_log_iff_exp_le hr]
  unfold exponent
  rw [div_le_iff₀ hd]
  unfold denominator
  constructor <;> intro h <;> linarith only [h]

/-- At 25 °C, λ = 2 and μ* = 0.10, the required effective scale is explicit. -/
theorem room_temperature_iff (scale : ℝ) :
    298.15 ≤ transition scale 2 0.1 ↔ 357.78 * Real.exp (65 / 37) ≤ scale := by
  rw [threshold_iff]
  norm_num [requiredScale, exponent, denominator]

private theorem exp_double_bounds {x lo hi : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hl : 0 ≤ lo)
    (lower : lo ≤ ∑ i ∈ Finset.range 8, x ^ i / i.factorial)
    (upper : (∑ i ∈ Finset.range 8, x ^ i / i.factorial) +
      x ^ 8 * (8 + 1) / ((Nat.factorial 8 : ℝ) * 8) ≤ hi) :
    lo * lo ≤ Real.exp (x + x) ∧ Real.exp (x + x) ≤ hi * hi := by
  have hlo := lower.trans (Real.sum_le_exp_of_nonneg hx 8)
  have hhi := (Real.exp_bound' hx hx' (n := 8) (by decide)).trans upper
  rw [Real.exp_add]
  exact ⟨mul_self_le_mul_self hl hlo, mul_self_le_mul_self (Real.exp_pos x).le hhi⟩

/-- The scale bounds use rational arithmetic and Taylor remainders. -/
theorem certified_scale_interval :
    2072 < 357.78 * Real.exp (65 / 37) ∧ 357.78 * Real.exp (65 / 37) < 2073 := by
  obtain ⟨lo, hi⟩ := exp_double_bounds (x := 65 / 74) (lo := 2.4069) (hi := 2.407)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
    (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  rw [show (65 / 37 : ℝ) = 65 / 74 + 65 / 74 by norm_num]
  constructor <;> linarith only [lo, hi]

/-- Using λ = 2.89 and ω_log in kelvin = 1075 (250 GPa, LaSc₂H₂₄,
Table 1 of doi:10.1073/pnas.2401840121), with μ* = 0.10.
The input correction is the product f₁ f₂. -/
theorem lasc_factor_iff (correction : ℝ) :
    298.15 ≤ transition (correction * 1075) 2.89 0.1 ↔
      17889 / 53750 * Real.exp (202280 / 130541) ≤ correction := by
  rw [threshold_iff]
  unfold requiredScale
  rw [show exponent 2.89 0.1 = 202280 / 130541 by norm_num [exponent, denominator]]
  constructor <;> intro h <;> linarith only [h]

theorem lasc_factor_interval :
    1.567 < 17889 / 53750 * Real.exp (202280 / 130541) ∧
      17889 / 53750 * Real.exp (202280 / 130541) < 1.568 := by
  obtain ⟨lo, hi⟩ := exp_double_bounds (x := 101140 / 130541) (lo := 2.17) (hi := 2.1702)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
    (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  rw [show (202280 / 130541 : ℝ) = 101140 / 130541 + 101140 / 130541 by norm_num]
  constructor <;> linarith only [lo, hi]

end ElectronicModels.AllenDynes
