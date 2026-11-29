import ElectronicModels.HubbardDimer
import Mathlib.Tactic.NormNum

noncomputable section

open Set

namespace ElectronicModels.Dimer

/-- Energy at equal site occupations and fixed double occupancy. -/
theorem cost_at_center (t U q : ℝ) :
    cost t U 0 q = U * q - 4 * t * (Real.sqrt q * Real.sqrt (1 - q)) := by
  have hs : Real.sqrt 2 * Real.sqrt (q / 2) = Real.sqrt q := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  unfold cost
  simp only [add_zero, sub_zero]
  calc
    _ = U * q - 4 * t * ((Real.sqrt 2 * Real.sqrt (q / 2)) * Real.sqrt (1 - q)) := by ring
    _ = _ := by rw [hs]

private theorem center_bound (t U : ℝ) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    (U - Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2 ≤ cost t U 0 q := by
  let x := 1 - 2 * q
  let y := 2 * Real.sqrt q * Real.sqrt (1 - q)
  have hcircle : x ^ 2 + y ^ 2 = 1 := by
    dsimp only [x, y]
    rw [mul_pow, mul_pow, Real.sq_sqrt hq.1, Real.sq_sqrt (sub_nonneg.mpr hq.2)]
    ring
  have hid : (U * x + 4 * t * y) ^ 2 + (U * y - 4 * t * x) ^ 2 =
      (U ^ 2 + 16 * t ^ 2) * (x ^ 2 + y ^ 2) := by ring
  rw [hcircle, mul_one] at hid
  have hb : U * x + 4 * t * y ≤ Real.sqrt (U ^ 2 + 16 * t ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith only [hid, sq_nonneg (U * y - 4 * t * x)])
  rw [cost_at_center]
  dsimp only [x, y] at hb
  linarith only [hb]

/-- At equal occupations the interacting functional has a closed form, including zero hopping. -/
theorem symmetric_functional {t U : ℝ} (ht : 0 ≤ t) (hU : 0 ≤ U) :
    functional t U 0 = (U - Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2 := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [atomic_limit hU (by norm_num)]
    simp [Real.sqrt_sq hU]
  let R := Real.sqrt (U ^ 2 + 16 * t ^ 2)
  have hrad : 0 < U ^ 2 + 16 * t ^ 2 := by nlinarith only [sq_nonneg U, sq_pos_of_pos htpos]
  have hR : 0 < R := Real.sqrt_pos.mpr hrad
  have hRsq : R ^ 2 = U ^ 2 + 16 * t ^ 2 := Real.sq_sqrt hrad.le
  let a := U / R
  let b := 4 * t / R
  have ha : a ≤ 1 := (div_le_one hR).mpr
    (Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg t]))
  have ha0 : 0 ≤ a := div_nonneg hU hR.le
  have hb0 : 0 ≤ b := div_nonneg (by positivity) hR.le
  have hunit : a ^ 2 + b ^ 2 = 1 := by
    change (U / R) ^ 2 + (4 * t / R) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hR.ne')]
    linarith only [hRsq]
  have hdot : U * a + 4 * t * b = R := by
    calc
      _ = (U ^ 2 + 16 * t ^ 2) / R := by dsimp only [a, b]; ring
      _ = R := (div_eq_iff hR.ne').mpr (by linarith only [hRsq])
  let q := (1 - a) / 2
  have hq : q ∈ Icc (0 : ℝ) 1 := by
    constructor <;> dsimp only [q] <;> linarith
  have hy : 2 * Real.sqrt q * Real.sqrt (1 - q) = b := by
    apply (sq_eq_sq₀ (by positivity) hb0).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hq.1, Real.sq_sqrt (sub_nonneg.mpr hq.2)]
    dsimp only [q]
    linarith only [hunit]
  have hopt : U * (1 - 2 * q) + 4 * t * (2 * Real.sqrt q * Real.sqrt (1 - q)) = R := by
    rw [hy, show 1 - 2 * q = a by dsimp only [q]; ring]
    exact hdot
  have hval : cost t U 0 q = (U - R) / 2 := by
    rw [cost_at_center]
    linarith only [hopt]
  have hmin (z : ℝ) (hz : z ∈ Icc |(0 : ℝ)| 1) : cost t U 0 q ≤ cost t U 0 z := by
    rw [hval]
    exact center_bound t U (by simpa only [abs_zero] using hz)
  exact (least_of_cost_min htpos.le (by simpa only [abs_zero] using hq) hmin).csInf_eq.trans hval

/-- The doubly occupied bonding orbital has q = 1/2 and energy U/2 − 2t. -/
theorem bonding_orbital_energy (t U : ℝ) : cost t U 0 (1 / 2) = U / 2 - 2 * t := by
  rw [cost_at_center, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← sq (Real.sqrt (1 / 2)), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

theorem correlated_example :
    functional 1 4 0 = 2 - 2 * Real.sqrt 2 ∧ cost 1 4 0 (1 / 2) = 0 := by
  constructor
  · rw [symmetric_functional (by norm_num) (by norm_num),
      show (4 ^ 2 + 16 * 1 ^ 2 : ℝ) = 4 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    ring
  · rw [bonding_orbital_energy]
    norm_num

end ElectronicModels.Dimer
