import ChemicalPhase.Sampling
import ChemicalPhase.MidpointOrthogonality
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Complex.BigOperators

/-! Deterministic stability of the midpoint cosine inverse for two unit-reference scans. -/

noncomputable section

open Polynomial
open scoped Polynomial BigOperators

namespace ChemicalPhase

/-- Physical frequency on the unit circle for scan index `k < N`. -/
def midpointNode (N k : ℕ) : ℂ :=
  Complex.exp ((midpointAngle N k : ℂ) * Complex.I)

/-- The actual complex nodes satisfy the hypotheses used for upper-semicircle sampling. -/
theorem midpointNode_upper {N k : ℕ} (hk : k < N) :
    Complex.normSq (midpointNode N k) = 1 ∧ 0 < (midpointNode N k).im := by
  have h := midpointAngle_mem_Ioo hk
  constructor
  · simp [midpointNode, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  · rw [midpointNode, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi h.1 h.2

theorem midpointNode_injOn (N : ℕ) : Set.InjOn (midpointNode N) (Set.Iio N) := by
  intro k hk l hl h
  have hk' := midpointAngle_mem_Ioo hk
  have hl' := midpointAngle_mem_Ioo hl
  apply (midpointAngle_strictMono (Nat.zero_lt_of_lt hk)).injective
  apply Real.injOn_cos ⟨hk'.1.le, hk'.2.le⟩ ⟨hl'.1.le, hl'.2.le⟩
  simpa only [midpointNode, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re h

/-- The measured real part from a bare reading and a unit-reference reading. -/
def midpointReading (I0 I1 : ℕ → ℝ) (k : ℕ) : ℝ :=
  (I1 k - I0 k - 1) / 2

/-- The constant cosine column has twice the squared norm of each positive mode. -/
def midpointScale (N j : ℕ) : ℝ :=
  (if j = 0 then 1 else 2) / (N : ℝ)

/-- Reconstruction for a single mode, using only the two arrays of measured intensities. -/
def midpointEstimate (N j : ℕ) (I0 I1 : ℕ → ℝ) : ℝ :=
  midpointScale N j * ∑ k ∈ Finset.range N, midpointReading I0 I1 k * midpointCos N j k

theorem midpoint_amplitude_re {N : ℕ} {p : ℝ[X]} (hp : p.natDegree < N) (k : ℕ) :
    (amplitude p (midpointNode N k)).re =
      ∑ i ∈ Finset.range N, p.coeff i * midpointCos N i k := by
  rw [amplitude, eval₂_eq_sum_range' Complex.ofRealHom hp, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofRealHom_eq_coe, Complex.re_ofReal_mul]
  congr 1
  rw [midpointNode, ← Complex.exp_nat_mul]
  rw [show (i : ℂ) * ((midpointAngle N k : ℂ) * Complex.I) =
      (((i : ℝ) * midpointAngle N k : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

private theorem midpoint_projection {N j : ℕ} {p : ℝ[X]}
    (hp : p.natDegree < N) (hj : j < N) :
    (∑ k ∈ Finset.range N, (amplitude p (midpointNode N k)).re * midpointCos N j k) =
      p.coeff j * (if j = 0 then (N : ℝ) else (N : ℝ) / 2) := by
  calc
    _ = ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range N,
        p.coeff i * (midpointCos N i k * midpointCos N j k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [midpoint_amplitude_re hp, Finset.sum_mul]
      simp only [mul_assoc]
    _ = ∑ i ∈ Finset.range N, p.coeff i * (∑ k ∈ Finset.range N,
        midpointCos N i k * midpointCos N j k) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
      · simp only [midpoint_gram hj hj, if_true]
      · intro i hi hij
        simp [midpoint_gram (Finset.mem_range.mp hi) hj, hij]

private theorem midpoint_projection_scaled {N j : ℕ} {p : ℝ[X]}
    (hp : p.natDegree < N) (hj : j < N) :
    midpointScale N j * (∑ k ∈ Finset.range N,
      (amplitude p (midpointNode N k)).re * midpointCos N j k) = p.coeff j := by
  have hN : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hj))
  rw [midpoint_projection hp hj]
  by_cases h : j = 0 <;> simp only [midpointScale, h, if_false, if_true] <;>
    field_simp [hN]
  all_goals ring

/-- Error identity valid for arbitrary real-valued readings, with no bound assumed. -/
theorem midpoint_error_identity {N j : ℕ} {p : ℝ[X]}
    (hp : p.natDegree < N) (hj : j < N) (I0 I1 : ℕ → ℝ) :
    midpointEstimate N j I0 I1 - p.coeff j =
      midpointScale N j * ∑ k ∈ Finset.range N,
        (midpointReading I0 I1 k - (amplitude p (midpointNode N k)).re) *
          midpointCos N j k := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
  rw [midpoint_projection_scaled hp hj]
  rfl

/-- Passing from two intensities to the real part preserves the per-reading error budget. -/
theorem midpoint_reading_error {N k : ℕ} {p : ℝ[X]} {I0 I1 : ℕ → ℝ} {ε : ℝ}
    (h0 : |I0 k - intensity p (midpointNode N k)| ≤ ε)
    (h1 : |I1 k - intensity (p + 1) (midpointNode N k)| ≤ ε) :
    |midpointReading I0 I1 k - (amplitude p (midpointNode N k)).re| ≤ ε := by
  rw [reference_intensity] at h1
  obtain ⟨h0l, h0u⟩ := abs_le.mp h0
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  unfold midpointReading
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Two scans, each accurate to ε at every midpoint. The bounds are ε for j=0 and 2ε
for every 0<j<N. The assumptions allow arbitrary dependence among the errors. -/
theorem midpoint_noise_bound {N j : ℕ} {p : ℝ[X]} (hp : p.natDegree < N) (hj : j < N)
    (I0 I1 : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h0 : ∀ k < N, |I0 k - intensity p (midpointNode N k)| ≤ ε)
    (h1 : ∀ k < N, |I1 k - intensity (p + 1) (midpointNode N k)| ≤ ε) :
    |midpointEstimate N j I0 I1 - p.coeff j| ≤ if j = 0 then ε else 2 * ε := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hs : 0 ≤ midpointScale N j := by
    unfold midpointScale
    split <;> positivity
  rw [midpoint_error_identity hp hj, abs_mul, abs_of_nonneg hs]
  calc
    _ ≤ midpointScale N j * ∑ k ∈ Finset.range N,
        |(midpointReading I0 I1 k - (amplitude p (midpointNode N k)).re) *
          midpointCos N j k| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hs
    _ ≤ midpointScale N j * ∑ _k ∈ Finset.range N, ε := by
      apply mul_le_mul_of_nonneg_left _ hs
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      calc
        _ ≤ ε * |midpointCos N j k| := mul_le_mul_of_nonneg_right
          (midpoint_reading_error (h0 k (Finset.mem_range.mp hk))
            (h1 k (Finset.mem_range.mp hk))) (abs_nonneg _)
        _ ≤ ε := mul_le_of_le_one_right hε (Real.abs_cos_le_one _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      by_cases h : j = 0 <;> simp only [midpointScale, h, if_true, if_false] <;>
        field_simp [hN.ne']
      all_goals ring

/-- Specializing to the exact physical readings gives the noiseless DCT-II inverse. -/
theorem midpoint_exact {N j : ℕ} {p : ℝ[X]} (hp : p.natDegree < N) (hj : j < N) :
    midpointEstimate N j (fun k => intensity p (midpointNode N k))
        (fun k => intensity (p + 1) (midpointNode N k)) = p.coeff j := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  simpa using midpoint_noise_bound hp hj
    (fun k => intensity p (midpointNode N k)) (fun k => intensity (p + 1) (midpointNode N k))
    (ε := 0) le_rfl (by simp) (by simp)

end ChemicalPhase
