import ChemicalPhase.MidpointNoise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Coordinatewise worst-case amplification for the midpoint inverse. -/

noncomputable section

open Polynomial
open scoped Polynomial

namespace ChemicalPhase

/-- Absolute row sum of the linear inverse taking the differenced scans to coefficients. -/
def midpointGain (N j : ℕ) : ℝ :=
  midpointScale N j * ∑ k ∈ Finset.range N, |midpointCos N j k|

/-- A deterministic bound on each coefficient, for errors in the two raw intensity scans. -/
theorem midpoint_error_le_gain {N j : ℕ} {p : ℝ[X]} {ε : ℝ}
    (hp : p.natDegree < N) (hj : j < N) (I0 I1 : ℕ → ℝ)
    (h0 : ∀ k < N, |I0 k - intensity p (midpointNode N k)| ≤ ε)
    (h1 : ∀ k < N, |I1 k - intensity (p + 1) (midpointNode N k)| ≤ ε) :
    |midpointEstimate N j I0 I1 - p.coeff j| ≤ midpointGain N j * ε := by
  let δ := fun k => midpointReading I0 I1 k - (amplitude p (midpointNode N k)).re
  have hs : 0 ≤ midpointScale N j := by
    unfold midpointScale
    split_ifs <;> positivity
  rw [midpoint_error_identity hp hj I0 I1, abs_mul, abs_of_nonneg hs]
  change midpointScale N j * |∑ k ∈ Finset.range N, δ k * midpointCos N j k| ≤ _
  calc
    _ ≤ midpointScale N j * ∑ k ∈ Finset.range N, |δ k * midpointCos N j k| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hs
    _ ≤ midpointScale N j * ∑ k ∈ Finset.range N, ε * |midpointCos N j k| := by
      apply mul_le_mul_of_nonneg_left _ hs
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (midpoint_reading_error (h0 k (Finset.mem_range.mp hk)) (h1 k (Finset.mem_range.mp hk)))
        (abs_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; unfold midpointGain; ring

/-- Cauchy-Schwarz and cosine orthogonality give a dimension-independent row bound. -/
theorem midpointGain_le_sqrt_two {N j : ℕ} (hj : j < N) (hj0 : j ≠ 0) :
    midpointGain N j ≤ Real.sqrt 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  let S := ∑ k ∈ Finset.range N, |midpointCos N j k|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have gram : (∑ k ∈ Finset.range N, midpointCos N j k ^ 2) = (N : ℝ) / 2 := by
    simpa [pow_two, hj0] using midpoint_gram hj hj
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun _ => (1 : ℝ)) (fun k => |midpointCos N j k|)
  have hSq : S ^ 2 ≤ (N : ℝ) * ((N : ℝ) / 2) := by
    simpa [S, gram] using cauchy
  have hsqrt : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hprod : 2 * S ≤ Real.sqrt 2 * N := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow, mul_pow, hsqrt]
    nlinarith only [hSq]
  change ((if j = 0 then 1 else 2) / (N : ℝ)) * S ≤ Real.sqrt 2
  rw [if_neg hj0, div_mul_eq_mul_div, div_le_iff₀ hN]
  exact hprod

/-- The sharper uniform error bound for every nonconstant coordinate of the original profile. -/
theorem midpoint_positive_error {N j : ℕ} {p : ℝ[X]} {ε : ℝ}
    (hp : p.natDegree < N) (hj : j < N) (hj0 : j ≠ 0) (hε : 0 ≤ ε) (I0 I1 : ℕ → ℝ)
    (h0 : ∀ k < N, |I0 k - intensity p (midpointNode N k)| ≤ ε)
    (h1 : ∀ k < N, |I1 k - intensity (p + 1) (midpointNode N k)| ≤ ε) :
    |midpointEstimate N j I0 I1 - p.coeff j| ≤ Real.sqrt 2 * ε :=
  (midpoint_error_le_gain hp hj I0 I1 h0 h1).trans
    (mul_le_mul_of_nonneg_right (midpointGain_le_sqrt_two hj hj0) hε)

end ChemicalPhase
