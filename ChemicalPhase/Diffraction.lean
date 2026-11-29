import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-dimensional, kinematic scattering model on the integer grid.
    A real polynomial encodes the scattering amplitude at each site as a coefficient. -/

noncomputable section

open Polynomial
open scoped Polynomial ComplexConjugate

namespace ChemicalPhase

/-- Complex scattering amplitude. A physical phase factor has modulus one. -/
def amplitude (p : ℝ[X]) (z : ℂ) : ℂ := p.eval₂ Complex.ofRealHom z

/-- The observed intensity, in a common normalization for both scans. -/
def intensity (p : ℝ[X]) (z : ℂ) : ℝ := Complex.normSq (amplitude p z)

/-- Coefficient D+k is the autocorrelation at displacement k if the support lies in [0,D]. -/
def patterson (D : ℕ) (p : ℝ[X]) : ℝ[X] := p * reflect D p

theorem amplitude_conj (p : ℝ[X]) (z : ℂ) :
    amplitude p (conj z) = conj (amplitude p z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [amplitude, eval₂_add, map_add] using congrArg₂ (· + ·) hp hq
  | monomial n a => simp [amplitude, eval₂_monomial]

theorem intensity_conj (p : ℝ[X]) (z : ℂ) :
    intensity p (conj z) = intensity p z := by
  simp [intensity, amplitude_conj]

private theorem unit_power_cancel (z : ℂ) (hz : Complex.normSq z = 1)
    {n D : ℕ} (hn : n ≤ D) : z ^ D * (conj z) ^ n = z ^ (D - n) := by
  calc
    z ^ D * (conj z) ^ n =
        (z ^ (D - n) * z ^ n) * (conj z) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hn]
    _ = z ^ (D - n) := by
      rw [mul_assoc, ← mul_pow, Complex.mul_conj, hz]
      simp

theorem amplitude_reflect {D : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ D)
    {z : ℂ} (hz : Complex.normSq z = 1) :
    amplitude (reflect D p) z = z ^ D * conj (amplitude p z) := by
  apply induction_with_natDegree_le
    (fun f : ℝ[X] => amplitude (reflect D f) z = z ^ D * conj (amplitude f z)) D
    _ _ _ p hp
  · simp [amplitude]
  · intro n a _ hn
    simp only [reflect_C_mul_X_pow, revAt_le hn, amplitude, eval₂_mul, eval₂_C,
      eval₂_X_pow, Complex.ofRealHom_eq_coe, map_mul, Complex.conj_ofReal, map_pow]
    rw [mul_left_comm, unit_power_cancel z hz hn]
  · intro f g _ _ hf hg
    simpa only [reflect_add, amplitude, eval₂_add, map_add, mul_add] using
      congrArg₂ (· + ·) hf hg

/-- The shifted Patterson polynomial evaluates to the measured intensity times a known phase. -/
theorem amplitude_patterson {D : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ D)
    {z : ℂ} (hz : Complex.normSq z = 1) :
    amplitude (patterson D p) z = z ^ D * (intensity p z : ℂ) := by
  change (p * reflect D p).eval₂ Complex.ofRealHom z = _
  rw [eval₂_mul]
  change amplitude p z * amplitude (reflect D p) z = _
  rw [amplitude_reflect hp hz, mul_left_comm, Complex.mul_conj]
  rfl

theorem intensity_eq_of_patterson_eq {D : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D)
    (h : patterson D p = patterson D q) {z : ℂ} (hz : Complex.normSq z = 1) :
    intensity p z = intensity q z := by
  have he : amplitude (patterson D p) z = amplitude (patterson D q) z :=
    congrArg (fun f => amplitude f z) h
  rw [amplitude_patterson hp hz, amplitude_patterson hq hz] at he
  have hn : z ≠ 0 := by intro h0; simp [h0] at hz
  exact Complex.ofReal_injective (mul_left_cancel₀ (pow_ne_zero D hn) he)

end ChemicalPhase
