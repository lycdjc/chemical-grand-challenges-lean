import ElectronicModels.HubbardDimer
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The singlet secular polynomial of the biased dimer and a certificate for
the six-amplitude variational minimum. Here the bias is Δ = vL − vR and the
constant vL + vR is subtracted. See Carrascal et al. (2015), Appendix A. -/

noncomputable section

open Set
open scoped ComplexConjugate

namespace ElectronicModels.Dimer

/-- Characteristic polynomial det(eI − H) of the three-dimensional singlet block. -/
def singletCubic (t U Δ e : ℝ) : ℝ :=
  e * ((e - U)^2 - Δ^2) - 4*t^2*(e - U)

/-- With rows indexed by left double, right double and separated singlet,
the singlet equations hold for an arbitrary complex amplitude vector. -/
def singletEquations (t U Δ e : ℝ) (l r s : ℂ) : Prop :=
  ((U + Δ - e : ℝ) : ℂ) * l = ((Real.sqrt 2 * t : ℝ) : ℂ) * s ∧
  ((U - Δ - e : ℝ) : ℂ) * r = ((Real.sqrt 2 * t : ℝ) : ℂ) * s ∧
  (e : ℂ) * s = -((Real.sqrt 2 * t : ℝ) : ℂ) * (l+r)

/-- Bias-dependent part of the repository's external-potential term. -/
theorem sitePotential_bias (vL vR d : ℝ) :
    sitePotential vL vR d = vL + vR + (vL - vR)*d := by
  unfold sitePotential
  ring

private theorem norms_complete (A g a : ℝ) (ha : A*a = g) (x s : ℂ) :
    A*‖x - (a:ℂ)*s‖^2 =
      A*‖x‖^2 + (g*a)*‖s‖^2 - 2*g*(conj x * s).re := by
  rw [← ha]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem square_decomposition {t U Δ e a b : ℝ}
    (ha : (U+Δ-e)*a = Real.sqrt 2*t) (hb : (U-Δ-e)*b = Real.sqrt 2*t)
    (hc : Real.sqrt 2*t*(a+b) = -e) {x : State} (hx : normalized x) :
    energy t U x + Δ*imbalance x - e =
      (U+Δ-e)*‖x.left - (a:ℂ)*x.singlet‖^2 +
      (U-Δ-e)*‖x.right - (b:ℂ)*x.singlet‖^2 - e*tripletWeight x := by
  rw [norms_complete _ _ _ ha, norms_complete _ _ _ hb]
  change doubles x + ‖x.singlet‖^2 + tripletWeight x = 1 at hx
  calc
    _ = energy t U x + Δ*imbalance x -
        e*(doubles x + ‖x.singlet‖^2 + tripletWeight x) := by rw [hx, mul_one]
    _ = _ := by
      unfold energy imbalance doubles
      rw [show Real.sqrt 2 * t * a * ‖x.singlet‖ ^ 2 =
        -e * ‖x.singlet‖ ^ 2 - Real.sqrt 2 * t * b * ‖x.singlet‖ ^ 2 by
          calc
            _ = (Real.sqrt 2*t*(a+b) - Real.sqrt 2*t*b)*‖x.singlet‖^2 := by ring
            _ = _ := by rw [hc]; ring]
      ring

private theorem root_ratios {t U Δ e : ℝ} (h : singletCubic t U Δ e = 0)
    (hA : e < U+Δ) (hB : e < U-Δ) :
    let g := Real.sqrt 2*t
    let a := g/(U+Δ-e)
    let b := g/(U-Δ-e)
    (U+Δ-e)*a=g ∧ (U-Δ-e)*b=g ∧ g*(a+b) = -e := by
  dsimp only
  have a0 : U+Δ-e ≠ 0 := ne_of_gt (sub_pos.mpr hA)
  have b0 : U-Δ-e ≠ 0 := ne_of_gt (sub_pos.mpr hB)
  have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  unfold singletCubic at h
  refine ⟨by field_simp, by field_simp, ?_⟩
  field_simp [a0, b0]
  linear_combination h + (2*U*t^2 - 2*e*t^2)*hsq

/-- An explicit unnormalized, nonzero singlet eigenvector for a low cubic root. -/
theorem biased_singlet_eigenvector {t U Δ e : ℝ} (h : singletCubic t U Δ e = 0)
    (hA : e < U+Δ) (hB : e < U-Δ) :
    singletEquations t U Δ e ((Real.sqrt 2*t/(U+Δ-e) : ℝ) : ℂ)
      ((Real.sqrt 2*t/(U-Δ-e) : ℝ) : ℂ) 1 := by
  obtain ⟨ha, hb, hc⟩ := root_ratios h hA hB
  unfold singletEquations
  simp only [mul_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    ← Complex.ofReal_neg, Complex.ofReal_inj]
  exact ⟨ha, hb, by nlinarith only [hc]⟩

private def scaledSinglet (a b c : ℝ) : State where
  left := (a*c : ℝ)
  right := (b*c : ℝ)
  singlet := c
  triplet := fun _ => 0

private theorem real_norm_sq (a : ℝ) : ‖(a:ℂ)‖^2 = a^2 := by
  rw [Complex.sq_norm, Complex.normSq_ofReal, sq]

/-- A root below all three diagonal entries gives the true minimum over the
whole two-electron sector. Its eigenvector gives the displayed density. -/
theorem biased_ground_certificate {t U Δ e : ℝ} (h : singletCubic t U Δ e = 0)
    (h0 : e < 0) (hA : e < U+Δ) (hB : e < U-Δ) :
    let a := Real.sqrt 2*t/(U+Δ-e)
    let b := Real.sqrt 2*t/(U-Δ-e)
    let d := (a^2-b^2)/(1+a^2+b^2)
    (∃ s : State, normalized s ∧ imbalance s = d ∧ energy t U s + Δ*d = e) ∧
    ∀ s : State, normalized s → e ≤ energy t U s + Δ*imbalance s := by
  dsimp only
  let a := Real.sqrt 2*t/(U+Δ-e)
  let b := Real.sqrt 2*t/(U-Δ-e)
  obtain ⟨ha, hb, hc⟩ := root_ratios h hA hB
  have dec (x : State) (hx : normalized x) := square_decomposition ha hb hc hx
  have wz : 0 < 1+a^2+b^2 := by positivity
  let c := (Real.sqrt (1+a^2+b^2))⁻¹
  have csq : c^2 = (1+a^2+b^2)⁻¹ := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt wz.le]
  let x := scaledSinglet a b c
  have hn : normalized x := by
    simp only [normalized, doubles, tripletWeight, x, scaledSinglet, norm_zero, zero_pow
      (by decide : 2 ≠ 0), Finset.sum_const_zero, real_norm_sq, mul_pow, csq, add_zero]
    field_simp [wz.ne']
    ring
  have hd : imbalance x = (a^2-b^2)/(1+a^2+b^2) := by
    simp only [imbalance, x, scaledSinglet, real_norm_sq, mul_pow, csq, div_eq_mul_inv]
    ring
  constructor
  · refine ⟨x, hn, hd, ?_⟩
    rw [← hd]
    have he := dec x hn
    change energy t U x + Δ * imbalance x - e =
      (U+Δ-e)*‖x.left - (a:ℂ)*x.singlet‖^2 +
      (U-Δ-e)*‖x.right - (b:ℂ)*x.singlet‖^2 - e*tripletWeight x at he
    simp [x, scaledSinglet, tripletWeight, Complex.ofReal_mul] at he
    simpa only [x, scaledSinglet, Complex.ofReal_mul, sub_eq_zero] using he
  · intro v hv
    have ht' : 0 ≤ tripletWeight v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hh := dec v hv
    have hAl := sub_nonneg.mpr hA.le
    have hBl := sub_nonneg.mpr hB.le
    have : 0 ≤ energy t U v + Δ*imbalance v - e := by
      rw [hh]
      exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg h0.le ht').trans
        (add_nonneg (mul_nonneg hAl (sq_nonneg _)) (mul_nonneg hBl (sq_nonneg _))))
    linarith only [this]

/-- Value of the original constrained-search functional at the density of
the ground branch, for arbitrary bias. -/
theorem biased_parametric_functional {t U Δ e : ℝ} (ht : 0 ≤ t)
    (h : singletCubic t U Δ e = 0) (h0 : e < 0) (hA : e < U+Δ) (hB : e < U-Δ) :
    let a := Real.sqrt 2*t/(U+Δ-e)
    let b := Real.sqrt 2*t/(U-Δ-e)
    let d := (a^2-b^2)/(1+a^2+b^2)
    functional t U d = e - Δ*d := by
  dsimp only
  obtain ⟨⟨s, hs, hd, he⟩, hm⟩ := biased_ground_certificate h h0 hA hB
  obtain ⟨q, _, _, least, hf⟩ := exact_constrained_search (U := U) ht
    (show |imbalance s| ≤ 1 from (doubles_feasible hs).1.trans (doubles_feasible hs).2)
  obtain ⟨v, hv, hvd, hve⟩ := least.1
  have hlow := hm v hv
  have hup := least.2 (show energy t U s ∈ energies t U (imbalance s) from ⟨s,hs,rfl,rfl⟩)
  rw [hvd, hve, ← hf] at hlow
  rw [← hf] at hup
  rw [← hd] at he ⊢
  linarith only [he, hlow, hup]

private theorem factored (t U Δ e : ℝ) :
    singletCubic t U Δ e = e*(U+Δ-e)*(U-Δ-e)+2*t^2*((U+Δ-e)+(U-Δ-e)) := by
  unfold singletCubic
  ring

private theorem low_root_exists {t U Δ : ℝ} (ht : 0 < t) :
    ∃ e : ℝ, singletCubic t U Δ e = 0 ∧ e < 0 ∧ e < U+Δ ∧ e < U-Δ := by
  rcases eq_or_ne Δ 0 with rfl | hd
  · let w := Real.sqrt (U^2+16*t^2)
    have tw : 0 ≤ U^2+16*t^2 := by positivity
    have hw : w^2 = U^2+16*t^2 := Real.sq_sqrt tw
    have hu : |U| < w := (Real.lt_sqrt (abs_nonneg U)).mpr (by
      rw [sq_abs]; nlinarith only [sq_pos_of_pos ht])
    have hUhi := lt_of_le_of_lt (le_abs_self U) hu
    have hUlo := lt_of_le_of_lt (neg_le_abs U) hu
    refine ⟨(U-w)/2, ?_, by linarith, by linarith, by linarith⟩
    unfold singletCubic
    linear_combination -(U+w)/8*hw
  let b := min 0 (min (U+Δ) (U-Δ))
  have hb0 : b ≤ 0 := min_le_left _ _
  have hb1 : b ≤ U+Δ := (min_le_right _ _).trans (min_le_left _ _)
  have hb2 : b ≤ U-Δ := (min_le_right _ _).trans (min_le_right _ _)
  have hprod : b*(U+Δ-b)*(U-Δ-b)=0 := by
    rcases min_choice (0:ℝ) (min (U+Δ) (U-Δ)) with h | h
    · change b = 0 at h
      rw [h]; ring
    · rcases min_choice (U+Δ) (U-Δ) with h' | h'
      · change b = _ at h
        rw [h,h']; ring
      · change b = _ at h
        rw [h,h']; ring
  have hsum : 0 < (U+Δ-b)+(U-Δ-b) := by
    by_contra! hn
    apply hd
    linarith only [hb1,hb2,hn]
  have hbp : 0 < singletCubic t U Δ b := by
    rw [factored, hprod, zero_add]
    positivity
  let l := b - (1 + 4*t^2)
  have hlb : l ≤ b := by dsimp [l]; nlinarith only [sq_nonneg t]
  let A := U+Δ-l
  let B := U-Δ-l
  have hA : 1 ≤ A := by dsimp [A,l]; nlinarith only [hb1,sq_nonneg t]
  have hB : 1 ≤ B := by dsimp [B,l]; nlinarith only [hb2,sq_nonneg t]
  have ha : 0 ≤ A := by linarith
  have hb : 0 ≤ B := by linarith
  have ha' : A ≤ A*B := by simpa using mul_le_mul_of_nonneg_left hB ha
  have hb' : B ≤ A*B := by simpa using mul_le_mul_of_nonneg_right hA hb
  have hlp : singletCubic t U Δ l ≤ 0 := by
    rw [factored]
    change l*A*B + 2*t^2*(A+B) ≤ 0
    have hk : l+4*t^2 ≤ 0 := by dsimp [l]; linarith
    have hgain := mul_le_mul_of_nonneg_left (add_le_add ha' hb')
      (show 0 ≤ 2*t^2 by positivity)
    nlinarith only [hgain, mul_nonpos_of_nonpos_of_nonneg hk (mul_nonneg ha hb)]
  have hc : Continuous (singletCubic t U Δ) := by unfold singletCubic; fun_prop
  obtain ⟨e, he, heq⟩ := intermediate_value_Icc hlb hc.continuousOn
    (show 0 ∈ Icc (singletCubic t U Δ l) (singletCubic t U Δ b) from ⟨hlp,hbp.le⟩)
  have heb : e < b := lt_of_le_of_ne he.2 (by rintro rfl; linarith)
  exact ⟨e, heq, heb.trans_le hb0, heb.trans_le hb1, heb.trans_le hb2⟩

/-- For strictly positive hopping the selected cubic root exists and is unique,
for every real bias and interaction. -/
theorem biased_ground_root {t : ℝ} (ht : 0 < t) (U Δ : ℝ) :
    ∃! e : ℝ, singletCubic t U Δ e = 0 ∧ e < 0 ∧ e < U+Δ ∧ e < U-Δ := by
  obtain ⟨e, h, h0, hA, hB⟩ := low_root_exists (U:=U) (Δ:=Δ) ht
  refine ⟨e, ⟨h, h0, hA, hB⟩, ?_⟩
  rintro u ⟨k,k0,kA,kB⟩
  obtain ⟨⟨s, hs, hd, he⟩, hm⟩ := biased_ground_certificate h h0 hA hB
  obtain ⟨⟨v, hv, vd, ve⟩, vm⟩ := biased_ground_certificate k k0 kA kB
  have hl := hm v hv
  have hu := vm s hs
  rw [hd, he] at hu
  rw [vd, ve] at hl
  exact le_antisymm hu hl

/-- The selected root is the smallest real root of the singlet polynomial. -/
theorem biased_lowest_root {t : ℝ} (ht : 0 < t) (U Δ : ℝ) :
    ∃ e : ℝ, IsLeast {u : ℝ | singletCubic t U Δ u = 0} e ∧
      e < 0 ∧ e < U+Δ ∧ e < U-Δ := by
  obtain ⟨e, ⟨h, h0, hA, hB⟩, unique⟩ := biased_ground_root ht U Δ
  refine ⟨e, ⟨h, ?_⟩, h0, hA, hB⟩
  intro u hu
  by_contra! hut
  have hue := unique u ⟨hu, hut.trans h0, hut.trans hA, hut.trans hB⟩
  exact hut.ne hue


/-- A biased, interacting dimer at a rational density. Both the cubic ground root
and the constrained-search value are rational with these parameters. -/
theorem biased_exact_example : functional 1 (3 / 2) (3 / 13) = -(33 / 26) := by
  have h := biased_parametric_functional (t := 1) (U := 3 / 2) (Δ := -1) (e := -(3 / 2))
    (by norm_num) (by norm_num [singletCubic]) (by norm_num) (by norm_num) (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  norm_num [div_pow, hsq] at h
  exact h

end ElectronicModels.Dimer
