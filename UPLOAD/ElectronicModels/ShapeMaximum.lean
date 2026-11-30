import ElectronicModels.LaScHydride
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The sharp spectral-ratio bound for the original Allen–Dynes shape factor. -/

noncomputable section

namespace ElectronicModels.AllenDynes

/-- Optimal rms-to-logarithmic frequency ratio for positive coupling. -/
def optimalRatio (coupling repulsion : ℝ) : ℝ :=
  1 + Real.sqrt (1 + (coupling / (1.82 * (1 + 6.3 * repulsion))) ^ 2)

/-- The maximum over physical ratios is attained uniquely at `optimalRatio`.
The inequality and its equality criterion in fact hold on the whole real line. -/
theorem shapeCorrection_sharp {coupling repulsion : ℝ}
    (hcoupling : 0 < coupling) (hrepulsion : 0 ≤ repulsion) :
    let a := optimalRatio coupling repulsion
    1 ≤ a ∧ ∀ r : ℝ,
      shapeCorrection coupling repulsion r ≤ a / 2 ∧
        (shapeCorrection coupling repulsion r = a / 2 ↔ r = a) := by
  let c : ℝ := 1.82 * (1 + 6.3 * repulsion)
  let b : ℝ := (coupling / c) ^ 2
  let a : ℝ := 1 + Real.sqrt (1 + b)
  change 1 ≤ a ∧ ∀ r : ℝ, shapeCorrection coupling repulsion r ≤ a / 2 ∧
    (shapeCorrection coupling repulsion r = a / 2 ↔ r = a)
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hs := Real.sq_sqrt (show 0 ≤ 1 + b by positivity)
  have ha : 2 < a := by
    have h := Real.lt_sqrt_of_sq_lt (show (1 : ℝ) ^ 2 < 1 + b by linarith)
    dsimp [a]
    linarith
  have hrel : coupling ^ 2 = c ^ 2 * (a ^ 2 - 2 * a) := by
    have hab : a ^ 2 - 2 * a = b := by dsimp [a]; nlinarith only [hs]
    rw [hab]
    dsimp [b]
    field_simp [hc.ne']
  refine ⟨by linarith only [ha], ?_⟩
  intro r
  let d := coupling ^ 2 + (c * r) ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hgap : a / 2 - shapeCorrection coupling repulsion r =
      (a - 2) * c ^ 2 * (r - a) ^ 2 / (2 * d) := by
    change a / 2 - (1 + (r - 1) * coupling ^ 2 / d) = _
    field_simp [hd.ne']
    dsimp [d]
    rw [hrel]
    ring
  have hp : 0 < (a - 2) * c ^ 2 := mul_pos (sub_pos.mpr ha) (by positivity)
  constructor
  · apply sub_nonneg.mp
    rw [hgap]
    positivity
  · constructor
    · intro he
      by_contra hne
      have hstrict : 0 < (a - 2) * c ^ 2 * (r - a) ^ 2 / (2 * d) :=
        div_pos (mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (by positivity)
      linarith only [hgap, he, hstrict]
    · rintro rfl
      have hzero : a / 2 - shapeCorrection coupling repulsion a = 0 := by
        simpa using hgap
      linarith only [hzero]

/-- For a positive logarithmic frequency, the same ratio uniquely maximizes
the whole interpolation with its fixed strong-coupling and exponential factors. -/
theorem fullTransition_sharp {logFrequency coupling repulsion : ℝ}
    (hT : 0 < logFrequency) (hcoupling : 0 < coupling) (hrepulsion : 0 ≤ repulsion) (r : ℝ) :
    let a := optimalRatio coupling repulsion
    fullTransition logFrequency r coupling repulsion ≤
      fullTransition logFrequency a coupling repulsion ∧
    (fullTransition logFrequency r coupling repulsion =
      fullTransition logFrequency a coupling repulsion ↔ r = a) := by
  let a := optimalRatio coupling repulsion
  have hshape := (shapeCorrection_sharp hcoupling hrepulsion).2
  have ha : shapeCorrection coupling repulsion a = a / 2 := (hshape a).2.mpr rfl
  let k := strongCorrection coupling repulsion * logFrequency / 1.2 *
    Real.exp (-(exponent coupling repulsion))
  have hk : 0 < k := by
    dsimp [k, strongCorrection]
    positivity
  have hformula (x : ℝ) :
      fullTransition logFrequency x coupling repulsion = shapeCorrection coupling repulsion x * k := by
    unfold fullTransition transition
    dsimp [k]
    ring
  change fullTransition logFrequency r coupling repulsion ≤
    fullTransition logFrequency a coupling repulsion ∧
    (fullTransition logFrequency r coupling repulsion =
    fullTransition logFrequency a coupling repulsion ↔ r = a)
  rw [hformula r, hformula a, ha]
  refine ⟨mul_le_mul_of_nonneg_right (hshape r).1 hk.le, ?_⟩
  rw [mul_left_inj' hk.ne']
  exact (hshape r).2

end ElectronicModels.AllenDynes
