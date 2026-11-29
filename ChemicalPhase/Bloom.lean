import ChemicalPhase.Diffraction
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.NormNum

/-! Bloom's 1977 collision-free homometric pair, with its diffraction and isometry checks. -/

open Polynomial
open scoped Polynomial

namespace ChemicalPhase

def bloomA : List ℕ := [0, 1, 4, 10, 12, 17]
def bloomB : List ℕ := [0, 1, 8, 11, 13, 17]

/-- One entry per unordered pair of site indices, retaining multiplicity. -/
def pairDistances : List ℕ → List ℕ
  | [] => []
  | x :: xs => xs.map (Nat.dist x) ++ pairDistances xs

theorem bloom_distances :
    (pairDistances bloomA).insertionSort (· ≤ ·) = [1,2,3,4,5,6,7,8,9,10,11,12,13,16,17] ∧
    (pairDistances bloomB).insertionSort (· ≤ ·) =
      (pairDistances bloomA).insertionSort (· ≤ ·) := by decide

/-- A rigid motion on the real line is a translation or a reflection followed by a translation.
    Membership forgets the order in which the sites are listed. -/
def congruentSites (s t : List ℕ) : Prop :=
  (∃ c : ℝ, ∀ x : ℝ, x ∈ s.map Nat.cast ↔ c + x ∈ t.map Nat.cast) ∨
  (∃ c : ℝ, ∀ x : ℝ, x ∈ s.map Nat.cast ↔ c - x ∈ t.map Nat.cast)

theorem bloom_not_congruent : ¬ congruentSites bloomA bloomB := by
  have bounds (x : ℝ) (hx : x ∈ bloomB.map Nat.cast) : 0 ≤ x ∧ x ≤ 17 := by
    norm_num [bloomB] at hx
    rcases hx with h | h | h | h | h | h <;> rw [h] <;> norm_num
  rintro (⟨c, h⟩ | ⟨c, h⟩)
  · have hlo := (bounds _ ((h 0).mp (by norm_num [bloomA]))).1
    have hhi := (bounds _ ((h 17).mp (by norm_num [bloomA]))).2
    have hc : c = 0 := by linarith
    have h4 := (h 4).mp (by norm_num [bloomA])
    norm_num [hc, bloomB] at h4
  · have hhi := (bounds _ ((h 0).mp (by norm_num [bloomA]))).2
    have hlo := (bounds _ ((h 17).mp (by norm_num [bloomA]))).1
    have hc : c = 17 := by linarith
    have h16 := (h 1).mp (by norm_num [bloomA])
    norm_num [hc, bloomB] at h16

noncomputable section

/-- Unit scatterers at the listed sites, all on the same length grid. -/
def sitePolynomial : List ℕ → ℝ[X]
  | [] => 0
  | n :: ns => X ^ n + sitePolynomial ns

private theorem degree_le_of_sites_le (s : List ℕ) {D : ℕ}
    (h : ∀ n ∈ s, n ≤ D) : (sitePolynomial s).natDegree ≤ D := by
  induction s with
  | nil => simp [sitePolynomial]
  | cons n ns ih =>
    apply natDegree_add_le_of_degree_le
    · simpa using h n (by simp)
    · exact ih (fun m hm => h m (List.mem_cons_of_mem _ hm))

theorem bloom_patterson : patterson 17 (sitePolynomial bloomA) =
    patterson 17 (sitePolynomial bloomB) := by
  simp only [patterson, bloomA, bloomB, sitePolynomial, reflect_add, reflect_monomial,
    reflect_zero, add_zero]
  norm_num [revAt]
  ring

/-- Exact equality at every physical frequency, with the same overall scale. -/
theorem bloom_same_intensity {z : ℂ} (hz : Complex.normSq z = 1) :
    intensity (sitePolynomial bloomA) z = intensity (sitePolynomial bloomB) z := by
  apply intensity_eq_of_patterson_eq _ _ bloom_patterson hz <;> apply degree_le_of_sites_le
  · intro n hn
    simp [bloomA] at hn
    omega
  · intro n hn
    simp [bloomB] at hn
    omega

/-- One frequency already distinguishes these two candidates with the reference in place. -/
theorem bloom_reference_at_minus_one :
    intensity (sitePolynomial bloomA) (-1) = 4 ∧
    intensity (sitePolynomial bloomB) (-1) = 4 ∧
    intensity (sitePolynomial bloomA + 1) (-1) = 9 ∧
    intensity (sitePolynomial bloomB + 1) (-1) = 1 := by
  norm_num [intensity, amplitude, bloomA, bloomB, sitePolynomial, eval₂_add, Complex.normSq_apply]

end
end ChemicalPhase
