import ChemicalPhase.MidpointNoise
import Mathlib.Tactic.Positivity

/-! Sharpness of the positive-mode error bound for any estimator of site 1,
using the two midpoint frequencies for a degree-one signed signal. -/

noncomputable section

open Polynomial
open scoped Polynomial

namespace ChemicalPhase

private theorem twoSiteNode_abs_re (k : Fin 2) :
    |(midpointNode 2 k).re| = Real.sqrt 2 / 2 := by
  unfold midpointNode midpointAngle
  norm_num only [Nat.cast_ofNat]
  rw [Complex.exp_ofReal_mul_I_re]
  obtain ⟨k, hk⟩ := k
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl
  · simp only [Fin.val_mk, Nat.cast_zero]
    rw [show ((0 : ℝ) + 1 / 2) * Real.pi / 2 = Real.pi / 4 by ring,
      Real.cos_pi_div_four, abs_of_nonneg (by positivity)]
  · simp only [Fin.val_mk, Nat.cast_one]
    rw [show ((1 : ℝ) + 1 / 2) * Real.pi / 2 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four, abs_neg, abs_of_nonneg (by positivity)]

private def twoSiteSignal (a : ℝ) : ℝ[X] := C (-(1/2 : ℝ)) + C a * X

private def twoSiteReading (s : ℝ) (k : Fin 2) : ℝ :=
  1/4 + s^2 * Complex.normSq (midpointNode 2 k)

private theorem twoSite_scan_errors (a s : ℝ) (h : s^2 = a^2) (k : Fin 2) :
    twoSiteReading s k - intensity (twoSiteSignal a) (midpointNode 2 k) = a * (midpointNode 2 k).re ∧
    twoSiteReading s k - intensity (twoSiteSignal a + 1) (midpointNode 2 k) =
      -(a * (midpointNode 2 k).re) := by
  constructor <;> rw [twoSiteReading, h] <;>
    norm_num [twoSiteSignal, intensity, amplitude, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

/-- With signed real weights and two midpoint frequencies, every deterministic estimator
of the weight at site 1 incurs error at least √2 ε for some degree-one-support signal.
The same nonnegative readout is reported for the bare and tagged scans. -/
theorem two_site_midpoint_minimax (eps : ℝ) (heps : 0 ≤ eps)
    (estimate : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) :
    ∃ (p : ℝ[X]) (readout : Fin 2 → ℝ), p.natDegree ≤ 1 ∧
      (∀ k, 0 ≤ readout k) ∧
      (∀ k, |readout k - intensity p (midpointNode 2 k)| ≤ eps ∧
        |readout k - intensity (p + 1) (midpointNode 2 k)| ≤ eps) ∧
      Real.sqrt 2 * eps ≤ |estimate readout readout - p.coeff 1| := by
  classical
  let s := Real.sqrt 2 * eps
  have hs : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg _) heps
  let R := twoSiteReading s
  let u := estimate R R
  let a := if 0 ≤ u then -s else s
  have ha : |a| = s := by
    dsimp only [a]
    split <;> simp [abs_of_nonneg hs]
  have hsq : s^2 = a^2 := by
    dsimp only [a]
    split <;> ring
  have harr (k : Fin 2) : |a * (midpointNode 2 k).re| = eps := by
    rw [abs_mul, ha, twoSiteNode_abs_re]
    calc
      s * (Real.sqrt 2 / 2) = (Real.sqrt 2)^2 / 2 * eps := by dsimp [s]; ring
      _ = eps := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
  refine ⟨twoSiteSignal a, R, ?_, ?_, ?_, ?_⟩
  · apply natDegree_add_le_of_degree_le (by simp)
    simpa using natDegree_C_mul_X_pow_le a 1
  · intro k
    change 0 ≤ 1 / 4 + s ^ 2 * Complex.normSq (midpointNode 2 k)
    exact add_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
  · intro k
    obtain ⟨h₀, h₁⟩ := twoSite_scan_errors a s hsq k
    change |twoSiteReading s k - _| ≤ eps ∧ |twoSiteReading s k - _| ≤ eps
    rw [h₀, h₁, abs_neg, harr]
    exact ⟨le_rfl, le_rfl⟩
  · have hc : (twoSiteSignal a).coeff 1 = a := by simp [twoSiteSignal, coeff_C_mul]
    rw [hc]
    change s ≤ |u - a|
    dsimp only [a]
    split
    · rename_i hu
      rw [abs_of_nonneg (by linarith : 0 ≤ u - -s)]
      linarith
    · rename_i hu
      rw [abs_of_nonpos (by linarith : u - s ≤ 0)]
      linarith

end ChemicalPhase
