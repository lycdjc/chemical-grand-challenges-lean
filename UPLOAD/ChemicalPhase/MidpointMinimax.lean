import ChemicalPhase.MidpointSharp
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-! Sharp coordinatewise minimax lower bound for arbitrary deterministic estimators
using the two complete, bounded-error intensity scans of a signed profile. -/

noncomputable section

open Polynomial
open scoped Polynomial BigOperators

namespace ChemicalPhase

private def midForward (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun k j => midpointCos N j k

private def midInverse (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k => midpointScale N j * midpointCos N j k

private theorem mid_inverse_mul (N : ℕ) : midInverse N * midForward N = 1 := by
  classical
  ext i j
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ k : Fin N, midpointScale N i * midpointCos N i k * midpointCos N j k) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => midpointScale N i * midpointCos N i k *
      midpointCos N j k), show (∑ k ∈ Finset.range N, midpointScale N i * midpointCos N i k *
      midpointCos N j k) = midpointScale N i * ∑ k ∈ Finset.range N,
      midpointCos N i k * midpointCos N j k by simp [Finset.mul_sum, mul_assoc],
    midpoint_gram i.isLt j.isLt]
  by_cases e : i = j
  · subst j
    by_cases e₀ : i.val = 0 <;> simp [midpointScale, e₀, hN.ne']
  · have v : i.val ≠ j.val := fun h => e (Fin.ext h)
    simp [v, e]

private def midPolynomial {N : ℕ} (b : Fin N → ℝ) : ℝ[X] :=
  ∑ i : Fin N, Polynomial.monomial i.val (b i)

private theorem midPolynomial_coeff {N : ℕ} (b : Fin N → ℝ) (i : Fin N) :
    (midPolynomial b).coeff i = b i := by
  classical
  simp [midPolynomial, finset_sum_coeff, Polynomial.coeff_monomial, ← Fin.ext_iff]

private theorem midPolynomial_degree {N : ℕ} (hN : 0 < N) (b : Fin N → ℝ) :
    (midPolynomial b).natDegree < N := by
  have h : (midPolynomial b).natDegree ≤ N-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (by have := i.isLt; omega)
  omega

private theorem midPolynomial_samples {N : ℕ} (v : Fin N → ℝ) (k : Fin N) :
    (amplitude (midPolynomial ((midInverse N).mulVec v)) (midpointNode N k)).re = v k := by
  let b := (midInverse N).mulVec v
  rw [midpoint_amplitude_re (midPolynomial_degree (Nat.zero_lt_of_lt k.isLt) _)]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [midPolynomial_coeff]
  change (∑ i : Fin N, b i * midpointCos N i k) = _
  have h : (midForward N).mulVec b = v := by
    dsimp [b]
    rw [Matrix.mulVec_mulVec, Matrix.mul_eq_one_comm.mp (mid_inverse_mul N), Matrix.one_mulVec]
  simpa [Matrix.mulVec, dotProduct, midForward, mul_comm] using congrFun h k

private def centeredProfile (q : ℝ[X]) : ℝ[X] := C (-(1/2 : ℝ)) + q

private theorem centered_errors (q : ℝ[X]) (z : ℂ) :
    (1 / 4 + intensity q z) - intensity (centeredProfile q) z = (amplitude q z).re ∧
    (1 / 4 + intensity q z) - intensity (centeredProfile q + 1) z = -(amplitude q z).re := by
  constructor <;> norm_num [centeredProfile, intensity, amplitude, Complex.normSq_apply,
    Complex.add_re, Complex.add_im] <;> ring

private theorem midpoint_gain_witness {N : ℕ} (j : Fin N) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ h : ℝ[X], h.natDegree < N ∧ h.coeff j = midpointGain N j * ε ∧
      ∀ k : Fin N, |(amplitude h (midpointNode N k)).re| ≤ ε := by
  classical
  let v : Fin N → ℝ := fun k => if 0 ≤ midpointCos N j k then ε else -ε
  let b := (midInverse N).mulVec v
  refine ⟨midPolynomial b, midPolynomial_degree (Nat.zero_lt_of_lt j.isLt) _, ?_, ?_⟩
  · rw [midPolynomial_coeff]
    change (∑ k : Fin N, (midpointScale N j * midpointCos N j k) * v k) = _
    calc
      _ = ∑ k : Fin N, (midpointScale N j * |midpointCos N j k|) * ε := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp [v]
        split
        · rename_i hc
          rw [abs_of_nonneg hc]
        · rename_i hc
          rw [abs_of_neg (lt_of_not_ge hc)]
          ring
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun k => |midpointCos N j k|)]
        rfl
  · intro k
    rw [midPolynomial_samples]
    dsimp [v]
    split <;> simp [abs_of_nonneg hε]

/-- The coordinatewise DCT row bound is minimax even among all deterministic estimators
given both full intensity scans. The adversarial data are nonnegative in each scan.
The polynomial coefficients are real and may be signed. -/
theorem midpoint_coordinate_minimax {N : ℕ} (j : Fin N) {ε : ℝ} (hε : 0 ≤ ε)
    (estimate : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) :
    ∃ (p : ℝ[X]) (readout : Fin N → ℝ), p.natDegree < N ∧
      (∀ k, 0 ≤ readout k) ∧
      (∀ k, |readout k - intensity p (midpointNode N k)| ≤ ε ∧
        |readout k - intensity (p + 1) (midpointNode N k)| ≤ ε) ∧
      midpointGain N j * ε ≤ |estimate readout readout - p.coeff j| := by
  obtain ⟨h, hdeg, hj, herr⟩ := midpoint_gain_witness j hε
  let R : Fin N → ℝ := fun k => 1 / 4 + intensity h (midpointNode N k)
  let center := (C (-(1/2 : ℝ))).coeff j
  let u := estimate R R - center
  let q := if 0 ≤ u then -h else h
  have hqdeg : q.natDegree < N := by dsimp [q]; split <;> simpa using hdeg
  have hqi (z : ℂ) : intensity q z = intensity h z := by
    dsimp [q]; split <;> simp [intensity, amplitude]
  have hqe (k : Fin N) : |(amplitude q (midpointNode N k)).re| ≤ ε := by
    dsimp [q]; split <;> simpa [amplitude] using herr k
  refine ⟨centeredProfile q, R, ?_, ?_, ?_, ?_⟩
  · have hN := Nat.zero_lt_of_lt j.isLt
    change (C (-(1/2 : ℝ)) + q).natDegree < N
    exact lt_of_le_of_lt (natDegree_add_le _ _)
      (max_lt (by simpa using hN) hqdeg)
  · intro k
    exact add_nonneg (by norm_num) (Complex.normSq_nonneg _)
  · intro k
    have hR : R k = 1 / 4 + intensity q (midpointNode N k) := by rw [hqi]
    rw [hR, (centered_errors q _).1, (centered_errors q _).2, abs_neg]
    exact ⟨hqe k, hqe k⟩
  · rw [centeredProfile, coeff_add]
    change _ ≤ |estimate R R - (center + q.coeff j)|
    rw [show estimate R R - (center + q.coeff j) = u - q.coeff j by dsimp [u]; ring]
    dsimp only [q]
    split
    · rename_i hu
      rw [coeff_neg, hj]
      linarith only [hu, le_abs_self (u - -(midpointGain N j * ε))]
    · rename_i hu
      rw [hj]
      linarith only [hu, neg_abs_le (u - midpointGain N j * ε)]

end ChemicalPhase
