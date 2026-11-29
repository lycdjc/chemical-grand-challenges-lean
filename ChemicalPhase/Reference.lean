import ChemicalPhase.Diffraction
import Mathlib.LinearAlgebra.Lagrange

/-! Two coherent scans with a known unit-amplitude reference at the origin. -/

noncomputable section

open Polynomial
open scoped Polynomial ComplexConjugate

namespace ChemicalPhase

/-- Adding 1 changes only the amplitude at site zero. -/
def contrast (D : ℕ) (p : ℝ[X]) : ℝ[X] :=
  patterson D (p + 1) - patterson D p

theorem contrast_expansion (D : ℕ) (p : ℝ[X]) :
    contrast D p = p * X ^ D + reflect D p + X ^ D := by
  simp only [contrast, patterson, reflect_add, reflect_one]
  ring

/-- Each coefficient away from the reference is read off directly. -/
theorem contrast_coeff_pos {D j : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ D) (hj : 0 < j) :
    (contrast D p).coeff (j + D) = p.coeff j := by
  have h : D < j + D := by omega
  rw [contrast_expansion, coeff_add, coeff_add, coeff_mul_X_pow, coeff_reflect,
    revAt_eq_self_of_lt h, coeff_eq_zero_of_natDegree_lt (hp.trans_lt h), coeff_X_pow]
  simp [Nat.ne_of_gt hj, h.ne, h.ne']

/-- The center also gives the amplitude already present at site zero. -/
theorem contrast_coeff_center (D : ℕ) (p : ℝ[X]) :
    (contrast D p).coeff D = 2 * p.coeff 0 + 1 := by
  have h : (p * X ^ D).coeff D = p.coeff 0 := by
    simpa using coeff_mul_X_pow p D 0
  rw [contrast_expansion, coeff_add, coeff_add, h, coeff_reflect, revAt_le (le_refl D),
    Nat.sub_self, coeff_X_pow_self]
  ring

theorem eq_of_contrast_eq {D : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D) (h : contrast D p = contrast D q) :
    p = q := by
  ext j
  cases j with
  | zero =>
    have h0 := congrArg (fun f : ℝ[X] => f.coeff D) h
    simp only [contrast_coeff_center] at h0
    linarith
  | succ j =>
    have hj := congrArg (fun f : ℝ[X] => f.coeff (j.succ + D)) h
    simpa only [contrast_coeff_pos hp (Nat.zero_lt_succ j),
      contrast_coeff_pos hq (Nat.zero_lt_succ j)] using hj

private theorem contrast_degree_le {D : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ D) :
    (contrast D p).natDegree ≤ 2 * D := by
  have hrefl : (reflect D p).natDegree ≤ D := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_reflect, revAt_eq_self_of_lt hn]
    exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt hn)
  rw [contrast_expansion]
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · have h := natDegree_mul_le (p := p) (q := X ^ D)
      rw [natDegree_X_pow] at h
      omega
    · omega
  · rw [natDegree_X_pow]
    omega

theorem amplitude_contrast {D : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ D)
    {z : ℂ} (hz : Complex.normSq z = 1) :
    amplitude (contrast D p) z =
      z ^ D * ((intensity (p + 1) z - intensity p z : ℝ) : ℂ) := by
  have htag : (p + 1).natDegree ≤ D :=
    natDegree_add_le_of_degree_le hp (by simp)
  change (patterson D (p + 1) - patterson D p).eval₂ Complex.ofRealHom z = _
  rw [eval₂_sub]
  change amplitude (patterson D (p + 1)) z - amplitude (patterson D p) z = _
  rw [amplitude_patterson htag hz, amplitude_patterson hp hz, Complex.ofReal_sub, mul_sub]

/-- Interpolate the shifted contrast from measured intensity differences at the supplied nodes. -/
def interpolateContrast (D : ℕ) (S : Finset ℂ) (delta : ℂ → ℝ) : ℂ[X] :=
  Lagrange.interpolate S id (fun z => z ^ D * (delta z : ℂ))

theorem interpolateContrast_correct {D : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ D)
    (S : Finset ℂ) (hsize : 2 * D < S.card) (hunit : ∀ z ∈ S, Complex.normSq z = 1)
    {delta : ℂ → ℝ} (hdata : ∀ z ∈ S, delta z = intensity (p + 1) z - intensity p z) :
    interpolateContrast D S delta = (contrast D p).map Complex.ofRealHom := by
  symm
  apply Lagrange.eq_interpolate_of_eval_eq _ Function.injective_id.injOn
  · exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      ((natDegree_map_le.trans (contrast_degree_le hp)).trans_lt hsize))
  · intro z hz
    change ((contrast D p).map Complex.ofRealHom).eval z = _
    rw [eval_map, hdata z hz]
    exact amplitude_contrast hp (hunit z hz)

/-- A coefficient reconstruction formula taking only D, the nodes and their measured contrasts. -/
def recoverCoefficient (D : ℕ) (S : Finset ℂ) (delta : ℂ → ℝ) (j : ℕ) : ℝ :=
  let c := interpolateContrast D S delta
  if j = 0 then ((c.coeff D).re - 1) / 2 else (c.coeff (j + D)).re

theorem recoverCoefficient_correct {D : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ D)
    (S : Finset ℂ) (hsize : 2 * D < S.card) (hunit : ∀ z ∈ S, Complex.normSq z = 1)
    {delta : ℂ → ℝ} (hdata : ∀ z ∈ S, delta z = intensity (p + 1) z - intensity p z)
    (j : ℕ) : recoverCoefficient D S delta j = p.coeff j := by
  unfold recoverCoefficient
  rw [interpolateContrast_correct hp S hsize hunit hdata]
  cases j with
  | zero => simp [coeff_map, contrast_coeff_center]
  | succ k => simp [coeff_map, contrast_coeff_pos hp (Nat.zero_lt_succ k)]

/-- Polynomial interpolation recovers the signal from exact scan differences at more than 2D
distinct unit-circle points, with no restrictions on where those points are sampled. -/
theorem two_scans_unique {D : ℕ} {p q : ℝ[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D)
    (S : Finset ℂ) (hsize : 2 * D < S.card) (hunit : ∀ z ∈ S, Complex.normSq z = 1)
    (hdata : ∀ z ∈ S,
      intensity (p + 1) z - intensity p z = intensity (q + 1) z - intensity q z) :
    p = q := by
  ext j
  let delta z := intensity (p + 1) z - intensity p z
  calc
    p.coeff j = recoverCoefficient D S delta j :=
      (recoverCoefficient_correct hp S hsize hunit (fun _ _ => rfl) j).symm
    _ = q.coeff j := recoverCoefficient_correct hq S hsize hunit hdata j

/-- Since the weights are real, D+1 distinct points on the open upper semicircle suffice.
Conjugate points are supplied by symmetry of the intensity. -/
theorem upper_semicircle_unique {D : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D)
    (S : Finset ℂ) (hsize : D < S.card)
    (hunit : ∀ z ∈ S, Complex.normSq z = 1) (hupper : ∀ z ∈ S, 0 < z.im)
    (hdata : ∀ z ∈ S,
      intensity (p + 1) z - intensity p z = intensity (q + 1) z - intensity q z) :
    p = q := by
  classical
  let mirrors := S.image (conj : ℂ → ℂ)
  have disj : Disjoint S mirrors := by
    apply Finset.disjoint_left.mpr
    intro z hz hm
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
    have hwpos := hupper w hw
    have hzpos := hupper (conj w) hz
    rw [Complex.conj_im] at hzpos
    linarith
  apply two_scans_unique hp hq (S ∪ mirrors)
  · rw [Finset.card_union_of_disjoint disj, show mirrors.card = S.card from
      Finset.card_image_of_injective S (starRingEnd ℂ).injective]
    omega
  · intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hunit z h
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      simpa using hunit w hw
  · intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hdata z h
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      simpa only [intensity_conj] using hdata w hw

end ChemicalPhase
