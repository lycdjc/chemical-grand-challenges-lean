import ElectronicModels.HubbardDimer

/-! Exact constrained-search minimum at zero repulsion for every physical imbalance.
Carrascal et al. (2015), §3.A, Eqs. (43)–(44). -/

noncomputable section

open Set

namespace ElectronicModels.Dimer

/-- Total double-occupation probability in the minimizing bonding orbital. -/
def noninteractingDoubles (d : ℝ) : ℝ := (1 + d ^ 2) / 2

private theorem noninteracting_feasible {d : ℝ} (hd : |d| ≤ 1) :
    noninteractingDoubles d ∈ Icc |d| 1 := by
  obtain ⟨hm, hp⟩ := abs_le.mp hd
  unfold noninteractingDoubles
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · nlinarith only [sq_nonneg (d + 1)]
  · nlinarith only [sq_nonneg (d - 1)]
  · nlinarith only [mul_nonneg (show 0 ≤ 1 + d by linarith)
                          (show 0 ≤ 1 - d by linarith)]

/-- Value of the scalar objective at the explicit minimizing double occupation. -/
theorem noninteracting_cost_at_witness (t : ℝ) {d : ℝ} (hd : |d| ≤ 1) :
    cost t 0 d (noninteractingDoubles d) = -2 * t * Real.sqrt (1 - d ^ 2) := by
  obtain ⟨hm, hp⟩ := abs_le.mp hd
  have hl : Real.sqrt ((noninteractingDoubles d + d) / 2) = (1 + d) / 2 := by
    rw [show (noninteractingDoubles d + d) / 2 = ((1 + d) / 2) ^ 2 by
      unfold noninteractingDoubles; ring, Real.sqrt_sq (show 0 ≤ (1 + d) / 2 by linarith)]
  have hr : Real.sqrt ((noninteractingDoubles d - d) / 2) = (1 - d) / 2 := by
    rw [show (noninteractingDoubles d - d) / 2 = ((1 - d) / 2) ^ 2 by
      unfold noninteractingDoubles; ring, Real.sqrt_sq (show 0 ≤ (1 - d) / 2 by linarith)]
  have hsing : Real.sqrt 2 * Real.sqrt (1 - noninteractingDoubles d) =
      Real.sqrt (1 - d ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    unfold noninteractingDoubles
    ring
  unfold cost
  rw [hl, hr, show (1+d)/2 + (1-d)/2 = 1 by ring, ← hsing]
  ring

private theorem noninteracting_lower_bound {t d q : ℝ} (ht : 0 ≤ t) (hq : q ∈ Icc |d| 1) :
    -2 * t * Real.sqrt (1 - d ^ 2) ≤ cost t 0 d q := by
  obtain ⟨hqlo, hqhi⟩ := hq
  obtain ⟨hm, hp⟩ := abs_le.mp hqlo
  let x := Real.sqrt ((q+d)/2)
  let y := Real.sqrt ((q-d)/2)
  let s := Real.sqrt (1-q)
  have hx : x^2 = (q+d)/2 := Real.sq_sqrt (by linarith)
  have hy : y^2 = (q-d)/2 := Real.sq_sqrt (by linarith)
  have hs : s^2 = 1-q := Real.sq_sqrt (by linarith)
  have htwo : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hid : 1 - d^2 = (Real.sqrt 2 * (x+y) * s)^2 + (2*x*y - s^2)^2 := by
    calc
      1 - d^2 = (2*x^2 + s^2) * (2*y^2 + s^2) := by rw [hx, hy, hs]; ring
      _ = _ := by simp only [mul_pow, htwo]; ring
  have hov : Real.sqrt 2 * (x+y) * s ≤ Real.sqrt (1 - d^2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hid, sq_nonneg (2*x*y - s^2)]
  calc
    _ ≤ -(2 * t) * (Real.sqrt 2 * (x+y) * s) := by
      nlinarith only [mul_le_mul_of_nonneg_left hov (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht)]
    _ = cost t 0 d q := by dsimp [cost, x, y, s]; ring

/-- The displayed energy is attained, and bounds every feasible six-amplitude state. -/
theorem noninteracting_least {t d : ℝ} (ht : 0 ≤ t) (hd : |d| ≤ 1) :
    IsLeast (energies t 0 d) (-2 * t * Real.sqrt (1 - d ^ 2)) := by
  have hq := noninteracting_feasible hd
  have hcost := noninteracting_cost_at_witness t hd
  rw [← hcost]
  apply least_of_cost_min ht hq
  intro y hy
  rw [hcost]
  exact noninteracting_lower_bound ht hy

/-- The exact noninteracting density functional, including the pure-site endpoints. -/
theorem noninteracting_functional {t d : ℝ} (ht : 0 ≤ t) (hd : |d| ≤ 1) :
    functional t 0 d = -2 * t * Real.sqrt (1 - d ^ 2) :=
  (noninteracting_least ht hd).csInf_eq

private theorem cost_split (t U d q : ℝ) :
    cost t U d q = cost t 0 d q + U * q := by unfold cost; ring

/-- The repulsion shift is bracketed by the least feasible and bonding-orbital
    double occupations, multiplied by the repulsion energy. -/
theorem repulsion_shift_bounds {t U d : ℝ} (ht : 0 ≤ t) (hU : 0 ≤ U) (hd : |d| ≤ 1) :
    U * |d| ≤ functional t U d - functional t 0 d ∧
      functional t U d - functional t 0 d ≤ U * noninteractingDoubles d := by
  obtain ⟨q, hq, hm, _, hf⟩ := exact_constrained_search (U := U) ht hd
  have hl := noninteracting_lower_bound ht hq
  have hu := hm _ (noninteracting_feasible hd)
  rw [cost_split t U d q, cost_split t U d (noninteractingDoubles d),
    noninteracting_cost_at_witness t hd] at hu
  rw [hf, cost_split, noninteracting_functional ht hd]
  constructor
  · linarith only [hl, mul_le_mul_of_nonneg_left hq.1 hU]
  · linarith only [hu]

end ElectronicModels.Dimer
