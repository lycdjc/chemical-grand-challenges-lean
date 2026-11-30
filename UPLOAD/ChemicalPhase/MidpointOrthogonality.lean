import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Orthogonality of the real cosine basis on the DCT-II midpoint grid. -/

noncomputable section
open scoped BigOperators
open Finset

namespace ChemicalPhase

/-- The sample with index `k < N` is on the open upper semicircle. -/
def midpointAngle (N k : ℕ) : ℝ := ((k : ℝ) + 1 / 2) * Real.pi / (N : ℝ)

/-- Cosine mode `j` evaluated at midpoint sample `k`. -/
def midpointCos (N j k : ℕ) : ℝ := Real.cos ((j : ℝ) * midpointAngle N k)

theorem midpointAngle_mem_Ioo {N k : ℕ} (hk : k < N) :
    midpointAngle N k ∈ Set.Ioo 0 Real.pi := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast (show k + 1 ≤ N by omega)
  unfold midpointAngle
  constructor
  · positivity
  · apply (div_lt_iff₀ hN).2
    have hhalf : (k : ℝ) + 1 / 2 < N := by linarith
    simpa [mul_comm] using mul_lt_mul_of_pos_right hhalf Real.pi_pos

theorem midpointAngle_strictMono {N : ℕ} (hN : 0 < N) : StrictMono (midpointAngle N) := by
  intro i j hij
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  unfold midpointAngle
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (add_lt_add_right hij' _) Real.pi_pos) (by exact_mod_cast hN)

@[simp] theorem midpointCos_zero (N k : ℕ) : midpointCos N 0 k = 1 := by
  simp [midpointCos]

/-- Summing the sine differences at the two edges of each bin telescopes. -/
private theorem sine_telescope (x : ℝ) (n : ℕ) :
    2 * Real.sin x * (∑ k ∈ range n, Real.cos ((2 * (k : ℝ) + 1) * x)) =
      Real.sin (2 * (n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    let a := (2 * (n : ℝ) + 1) * x
    have hl : 2 * (n : ℝ) * x = a - x := by dsimp [a]; ring
    have hr : 2 * ((n : ℝ) + 1) * x = a + x := by dsimp [a]; ring
    change Real.sin (2 * (n : ℝ) * x) + 2 * Real.sin x * Real.cos a =
      Real.sin (2 * ((n : ℝ) + 1) * x)
    rw [hl, hr, Real.sin_sub, Real.sin_add]
    ring

/-- All nonconstant modes below the first alias (mode `2*N`) have zero sample sum. -/
theorem midpoint_cos_sum_zero {N m : ℕ} (hm : 0 < m) (hmN : m < 2 * N) :
    (∑ k ∈ range N, midpointCos N m k) = 0 := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmN' : (m : ℝ) < 2 * N := by exact_mod_cast hmN
  let x := (m : ℝ) * Real.pi / (2 * N)
  have hx : 0 < x := by dsimp [x]; positivity
  have hxp : x < Real.pi := by
    dsimp [x]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)).2
    simpa [mul_comm] using mul_lt_mul_of_pos_right hmN' Real.pi_pos
  have hs := sine_telescope x N
  have hend : 2 * (N : ℝ) * x = (m : ℝ) * Real.pi := by
    dsimp [x]
    field_simp [hN.ne']
  rw [hend, Real.sin_nat_mul_pi] at hs
  have hsum := (mul_eq_zero.mp hs).resolve_left
    (mul_ne_zero (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hx hxp).ne')
  calc
    (∑ k ∈ range N, midpointCos N m k) =
        ∑ k ∈ range N, Real.cos ((2 * (k : ℝ) + 1) * x) := by
      apply sum_congr rfl
      intro k _
      unfold midpointCos midpointAngle
      congr 1
      dsimp [x]
      field_simp [hN.ne']
      ring
    _ = 0 := hsum

private theorem midpoint_product_sum {N i j : ℕ} (hij : i ≤ j) :
    2 * (∑ k ∈ range N, midpointCos N i k * midpointCos N j k) =
      (∑ k ∈ range N, midpointCos N (i+j) k) + ∑ k ∈ range N, midpointCos N (j-i) k := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [midpointCos, Nat.cast_add, Nat.cast_sub hij, add_mul, sub_mul,
    Real.cos_add, Real.cos_sub]
  ring

private theorem midpoint_gram_ordered {N i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≤ j) :
    (∑ k ∈ range N, midpointCos N i k * midpointCos N j k) =
      if i = j then (if i = 0 then (N : ℝ) else (N : ℝ) / 2) else 0 := by
  have h := midpoint_product_sum (N := N) hij
  by_cases he : i = j
  · subst j
    by_cases hz : i = 0
    · subst i
      simp
    · rw [midpoint_cos_sum_zero (by omega : 0 < i+i) (by omega : i+i < 2*N),
        Nat.sub_self] at h
      simp only [midpointCos_zero, sum_const, card_range, nsmul_eq_mul, mul_one, zero_add] at h
      simp [hz]
      linarith
  · rw [midpoint_cos_sum_zero (by omega : 0 < i+j) (by omega : i+j < 2*N),
        midpoint_cos_sum_zero (by omega : 0 < j-i) (by omega : j-i < 2*N)] at h
    rw [if_neg he]
    linarith

/-- The Gram matrix of the first `N` cosine modes on the `N` midpoints. -/
theorem midpoint_gram {N i j : ℕ} (hi : i < N) (hj : j < N) :
    (∑ k ∈ range N, midpointCos N i k * midpointCos N j k) =
      if i = j then (if i = 0 then (N : ℝ) else (N : ℝ) / 2) else 0 := by
  by_cases hij : i ≤ j
  · exact midpoint_gram_ordered hi hj hij
  · have hne : i ≠ j := by omega
    simpa only [mul_comm, if_neg hne, if_neg hne.symm] using
      (midpoint_gram_ordered hj hi (by omega))

end ChemicalPhase
