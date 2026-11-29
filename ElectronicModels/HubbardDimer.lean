import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Norm
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two-electron sector of the two-site Hubbard model in a spin-adapted basis.
The signs of the basis vectors are chosen so both singlet hopping matrix elements are negative.
The three triplets are retained throughout the constrained search. -/

noncomputable section

open Set
open scoped ComplexConjugate

namespace ElectronicModels.Dimer

/-- Doubly occupied left/right sites, the singly occupied singlet and three triplets. -/
structure State where
  left : ℂ
  right : ℂ
  singlet : ℂ
  triplet : Fin 3 → ℂ

def doubles (s : State) : ℝ := ‖s.left‖ ^ 2 + ‖s.right‖ ^ 2
def imbalance (s : State) : ℝ := ‖s.left‖ ^ 2 - ‖s.right‖ ^ 2
def tripletWeight (s : State) : ℝ := ∑ i, ‖s.triplet i‖ ^ 2
def normalized (s : State) : Prop := doubles s + ‖s.singlet‖ ^ 2 + tripletWeight s = 1

/-- Expectation of hopping plus on-site repulsion. External site potentials are excluded. -/
def energy (t U : ℝ) (s : State) : ℝ :=
  U * doubles s - (2 * Real.sqrt 2 * t) *
    ((conj s.left * s.singlet).re + (conj s.right * s.singlet).re)

def energies (t U d : ℝ) : Set ℝ :=
  {e | ∃ s : State, normalized s ∧ imbalance s = d ∧ energy t U s = e}

/-- Pure-state lattice constrained-search functional on the physical interval |d| ≤ 1. -/
def functional (t U d : ℝ) : ℝ := sInf (energies t U d)

/-- Minimum at fixed imbalance d and fixed double-occupation probability q. -/
def cost (t U d q : ℝ) : ℝ :=
  U * q - (2 * Real.sqrt 2 * t) *
    ((Real.sqrt ((q + d) / 2) + Real.sqrt ((q - d) / 2)) * Real.sqrt (1 - q))

private theorem triplet_nonneg (s : State) : 0 ≤ tripletWeight s :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem doubles_feasible {s : State} (hs : normalized s) :
    doubles s ∈ Icc |imbalance s| 1 := by
  have hw := triplet_nonneg s
  constructor
  · rw [abs_le]
    unfold doubles imbalance
    constructor <;> nlinarith only [sq_nonneg ‖s.left‖, sq_nonneg ‖s.right‖]
  · unfold normalized at hs
    nlinarith only [hw, hs, sq_nonneg ‖s.singlet‖]

private theorem overlap_le (a b : ℂ) : (conj a * b).re ≤ ‖a‖ * ‖b‖ := by
  simpa only [Complex.norm_mul, Complex.norm_conj] using Complex.re_le_norm (conj a * b)

theorem state_cost_bound {t : ℝ} (ht : 0 ≤ t) (U : ℝ) {s : State} (hs : normalized s) :
    cost t U (imbalance s) (doubles s) ≤ energy t U s := by
  have hleft : Real.sqrt ((doubles s + imbalance s) / 2) = ‖s.left‖ := by
    rw [show (doubles s + imbalance s) / 2 = ‖s.left‖ ^ 2 by unfold doubles imbalance; ring,
      Real.sqrt_sq (norm_nonneg _)]
  have hright : Real.sqrt ((doubles s - imbalance s) / 2) = ‖s.right‖ := by
    rw [show (doubles s - imbalance s) / 2 = ‖s.right‖ ^ 2 by unfold doubles imbalance; ring,
      Real.sqrt_sq (norm_nonneg _)]
  have hsing : ‖s.singlet‖ ≤ Real.sqrt (1 - doubles s) := by
    apply Real.le_sqrt_of_sq_le
    unfold normalized at hs
    linarith only [hs, triplet_nonneg s]
  unfold cost energy
  rw [hleft, hright]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ‖s.left‖ * ‖s.singlet‖ + ‖s.right‖ * ‖s.singlet‖ :=
      add_le_add (overlap_le _ _) (overlap_le _ _)
    _ = (‖s.left‖ + ‖s.right‖) * ‖s.singlet‖ := (add_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsing (by positivity)

private def aligned (d q : ℝ) : State where
  left := Real.sqrt ((q + d) / 2)
  right := Real.sqrt ((q - d) / 2)
  singlet := Real.sqrt (1 - q)
  triplet := fun _ => 0

/-- The phase-aligned singlet realizes the bound, including both ends of the interval. -/
theorem cost_attained (t U : ℝ) {d q : ℝ} (hq : q ∈ Icc |d| 1) :
    ∃ s : State, normalized s ∧ imbalance s = d ∧ doubles s = q ∧ energy t U s = cost t U d q := by
  obtain ⟨hqlo, hqhi⟩ := hq
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hqlo
  have hl : 0 ≤ (q + d) / 2 := by linarith
  have hr : 0 ≤ (q - d) / 2 := by linarith
  have hs : 0 ≤ 1 - q := by linarith
  have hdouble : doubles (aligned d q) = q := by
    simp only [doubles, aligned, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hl, Real.sq_sqrt hr]
    ring
  refine ⟨aligned d q, ?_, ?_, hdouble, ?_⟩
  · unfold normalized
    rw [hdouble]
    simp [tripletWeight, aligned, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs]
  · simp only [imbalance, aligned, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hl, Real.sq_sqrt hr]
    ring
  · unfold energy
    rw [hdouble]
    simp [cost, aligned, Complex.mul_re, add_mul]

/-- A scalar minimizer gives a genuine minimizing two-electron state at the requested density. -/
theorem least_of_cost_min {t U d q : ℝ} (ht : 0 ≤ t) (hq : q ∈ Icc |d| 1)
    (hmin : ∀ y ∈ Icc |d| 1, cost t U d q ≤ cost t U d y) :
    IsLeast (energies t U d) (cost t U d q) := by
  obtain ⟨s, hs, hd, _, he⟩ := cost_attained t U hq
  refine ⟨⟨s, hs, hd, he⟩, ?_⟩
  rintro _ ⟨v, hv, rfl, rfl⟩
  exact (hmin _ (doubles_feasible hv)).trans (state_cost_bound ht U hv)

/-- The constrained search over all six complex amplitudes reduces to one real variable.
Both minima exist for every representable density. -/
theorem exact_constrained_search {t U d : ℝ} (ht : 0 ≤ t) (hd : |d| ≤ 1) :
    ∃ q ∈ Icc |d| 1,
      (∀ y ∈ Icc |d| 1, cost t U d q ≤ cost t U d y) ∧
      IsLeast (energies t U d) (cost t U d q) ∧ functional t U d = cost t U d q := by
  have hc : Continuous (cost t U d) := by unfold cost; fun_prop
  obtain ⟨q, hq, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd) hc.continuousOn
  have hmin := isMinOn_iff.mp hm
  have hleast := least_of_cost_min ht hq hmin
  exact ⟨q, hq, hmin, hleast, hleast.csInf_eq⟩

/-- External potential energy with mean occupations n_L = 1 + d and n_R = 1 − d. -/
def sitePotential (vL vR d : ℝ) : ℝ := vL * (1 + d) + vR * (1 - d)

/-- Minimizing the density functional in an external potential gives the full ground energy. -/
theorem ground_energy_from_density {t : ℝ} (ht : 0 ≤ t) (U vL vR : ℝ) :
    sInf {e : ℝ | ∃ s : State, normalized s ∧
      e = energy t U s + sitePotential vL vR (imbalance s)} =
    sInf {e : ℝ | ∃ d : ℝ, |d| ≤ 1 ∧ e = functional t U d + sitePotential vL vR d} := by
  apply csInf_eq_csInf_of_forall_exists_le
  · rintro _ ⟨s, hs, rfl⟩
    have hq := doubles_feasible hs
    have hd := hq.1.trans hq.2
    obtain ⟨_, _, _, hleast, heq⟩ := exact_constrained_search (U := U) ht hd
    refine ⟨_, ⟨imbalance s, hd, rfl⟩, add_le_add_right ?_ _⟩
    rw [heq]
    exact hleast.2 ⟨s, hs, rfl, rfl⟩
  · rintro _ ⟨d, hd, rfl⟩
    obtain ⟨_, _, _, hleast, heq⟩ := exact_constrained_search (U := U) ht hd
    obtain ⟨s, hs, hden, he⟩ := hleast.1
    exact ⟨_, ⟨s, hs, rfl⟩, by rw [he, hden, heq]⟩

/-- With hopping switched off the functional is the exact, nonsmooth function U |d|. -/
theorem atomic_limit {U d : ℝ} (hU : 0 ≤ U) (hd : |d| ≤ 1) :
    functional 0 U d = U * |d| := by
  have hq : |d| ∈ Icc |d| 1 := ⟨le_rfl, hd⟩
  have hm (y : ℝ) (hy : y ∈ Icc |d| 1) : cost 0 U d |d| ≤ cost 0 U d y := by
    simpa [cost] using mul_le_mul_of_nonneg_left hy.1 hU
  simpa [functional, cost] using (least_of_cost_min (le_refl 0) hq hm).csInf_eq

end ElectronicModels.Dimer
