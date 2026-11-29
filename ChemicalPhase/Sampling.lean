import ChemicalPhase.Reference
import Mathlib.Data.Complex.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Polynomial.Basic

/-! A matching lower bound when the finite scattering profile may have arbitrary real weights. -/

noncomputable section

open Polynomial
open scoped Polynomial

namespace ChemicalPhase

/-- Interference with the reference measures the real part of the original amplitude. -/
theorem reference_intensity (p : ℝ[X]) (z : ℂ) :
    intensity (p + 1) z = intensity p z + 2 * (amplitude p z).re + 1 := by
  have ha : amplitude (p + 1) z = amplitude p z + 1 := by simp [amplitude, eval₂_add]
  simp only [intensity, ha, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, add_zero]
  ring

private def realPartSamples (D : ℕ) (S : Finset ℂ) :
    degreeLT ℝ (D + 1) →ₗ[ℝ] (S → ℝ) :=
  LinearMap.pi fun z => (Complex.reLm.comp (aeval (z : ℂ)).toLinearMap).comp
    (degreeLT ℝ (D + 1)).subtype

/-- Any choice of at most D frequencies admits distinct signed profiles of degree at most D
whose two entire arrays (unreferenced and referenced) agree on those frequencies. -/
theorem too_few_samples {D : ℕ} (S : Finset ℂ) (hsize : S.card ≤ D) :
    ∃ p q : ℝ[X], p ≠ q ∧ p.natDegree ≤ D ∧ q.natDegree ≤ D ∧
      ∀ z ∈ S, intensity p z = intensity q z ∧ intensity (p + 1) z = intensity (q + 1) z := by
  classical
  let L := realPartSamples D S
  have hni : ¬ Function.Injective L := by
    intro hinj
    have hdim := LinearMap.finrank_le_finrank_of_injective hinj
    rw [(degreeLTEquiv ℝ (D + 1)).finrank_eq] at hdim
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe] at hdim
    omega
  have hw : ∃ v, L v = 0 ∧ v ≠ 0 := by
    by_contra! h
    apply hni
    intro x y hxy
    apply sub_eq_zero.mp
    exact h (x - y) (by simp [map_sub, hxy])
  obtain ⟨v, hv, hv0⟩ := hw
  let p : ℝ[X] := v.1
  have hp0 : p ≠ 0 := by
    intro h
    exact hv0 (Subtype.ext h)
  have hd : p.natDegree ≤ D := by
    have hh : p.degree < (D + 1 : ℕ) := mem_degreeLT.mp v.2
    rw [degree_eq_natDegree hp0, Nat.cast_lt] at hh
    omega
  have hne : p ≠ -p := by
    intro h
    have htwo : (2 : ℝ[X]) * p = 0 := calc
      2 * p = p + p := two_mul _
      _ = p + -p := congrArg (fun t => p + t) h
      _ = 0 := add_neg_cancel _
    exact hp0 ((mul_eq_zero.mp htwo).resolve_left (by norm_num))
  refine ⟨p, -p, hne, hd, ?_, ?_⟩
  · simpa only [natDegree_neg] using hd
  · intro z hz
    have hr : (amplitude p z).re = 0 := congrFun hv ⟨z, hz⟩
    have hneg : amplitude (-p) z = -amplitude p z := by simp [amplitude]
    have hi : intensity (-p) z = intensity p z := by simp [intensity, hneg]
    refine ⟨hi.symm, ?_⟩
    rw [reference_intensity, reference_intensity, hi, hneg, Complex.neg_re, hr]
    ring

end ChemicalPhase
