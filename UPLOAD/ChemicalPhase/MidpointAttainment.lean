import ChemicalPhase.MidpointSharp

/-! The coordinate gain of the midpoint estimator is an exact worst-case constant. -/

noncomputable section

open Polynomial
open scoped Polynomial

namespace ChemicalPhase

/-- Every row gain can be attained by opposite errors of size ε in the two scans.
The witness works for each fixed underlying signal. -/
theorem midpointGain_attained {N j : ℕ} {p : ℝ[X]} {ε : ℝ}
    (hp : p.natDegree < N) (hj : j < N) (hε : 0 ≤ ε) :
    ∃ I0 I1 : ℕ → ℝ,
      (∀ k < N, |I0 k - intensity p (midpointNode N k)| = ε ∧
        |I1 k - intensity (p + 1) (midpointNode N k)| = ε) ∧
      midpointEstimate N j I0 I1 - p.coeff j = midpointGain N j * ε := by
  let e (k : ℕ) := if 0 ≤ midpointCos N j k then ε else -ε
  let I0 (k : ℕ) := intensity p (midpointNode N k) - e k
  let I1 (k : ℕ) := intensity (p + 1) (midpointNode N k) + e k
  have he (k : ℕ) : |e k| = ε := by
    dsimp only [e]
    split <;> simp [abs_of_nonneg hε]
  refine ⟨I0, I1, ?_, ?_⟩
  · intro k _
    dsimp only [I0, I1]
    rw [show intensity p (midpointNode N k) - e k - intensity p (midpointNode N k) =
          -(e k) by ring, abs_neg, add_sub_cancel_left, he]
    exact ⟨rfl, rfl⟩
  · have hd (k : ℕ) : midpointReading I0 I1 k - (amplitude p (midpointNode N k)).re = e k := by
      dsimp only [midpointReading, I0, I1]
      rw [reference_intensity]
      ring
    have hprod (k : ℕ) : e k * midpointCos N j k = ε * |midpointCos N j k| := by
      dsimp only [e]
      split
      · rename_i h
        rw [abs_of_nonneg h]
      · rename_i h
        rw [abs_of_neg (lt_of_not_ge h)]
        ring
    rw [midpoint_error_identity hp hj]
    simp_rw [hd, hprod]
    rw [← Finset.mul_sum]
    unfold midpointGain
    ring

/-- The same value occurs even if both measured intensities must be nonnegative.
A constant signal of amplitude 1+ε supplies sufficient baseline intensity. -/
theorem midpointGain_attained_nonnegative {N j : ℕ} {ε : ℝ} (hj : j < N) (hε : 0 ≤ ε) :
    ∃ (p : ℝ[X]) (I0 I1 : ℕ → ℝ), p.natDegree < N ∧
      (∀ k < N, 0 ≤ I0 k ∧ 0 ≤ I1 k ∧
        |I0 k - intensity p (midpointNode N k)| ≤ ε ∧
        |I1 k - intensity (p + 1) (midpointNode N k)| ≤ ε) ∧
      midpointEstimate N j I0 I1 - p.coeff j = midpointGain N j * ε := by
  let p : ℝ[X] := C (1 + ε)
  have hp : p.natDegree < N := by simpa [p] using Nat.zero_lt_of_lt hj
  obtain ⟨I0, I1, hread, hgain⟩ := midpointGain_attained hp hj hε
  refine ⟨p, I0, I1, hp, ?_, hgain⟩
  intro k hk
  obtain ⟨h0, h1⟩ := hread k hk
  have base0 : ε ≤ intensity p (midpointNode N k) := by
    simp [p, intensity, amplitude, Complex.normSq_apply]
    nlinarith [sq_nonneg ε]
  have base1 : ε ≤ intensity (p + 1) (midpointNode N k) := by
    rw [reference_intensity]
    have hr : (amplitude p (midpointNode N k)).re = 1 + ε := by simp [p, amplitude]
    rw [hr]
    linarith
  exact ⟨by linarith [(abs_le.mp h0.le).1], by linarith [(abs_le.mp h1.le).1], h0.le, h1.le⟩

end ChemicalPhase
