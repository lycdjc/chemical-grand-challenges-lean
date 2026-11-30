import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Radial differential equations for the three-dimensional two-electron Hooke atom
at oscillator frequency ω = 1/2, in atomic units. The radii are |(r₁+r₂)/2| and
|r₁-r₂|. Each ODE is asserted on positive radii. The cusp uses a right derivative. -/

noncomputable section

namespace ElectronicModels.Hooke

private def gaussian (c x : ℝ) : ℝ := Real.exp (c * x^2)

/-- Center-of-mass radial factor, with center-of-mass coordinate (r₁+r₂)/2. -/
def centerRadial (R : ℝ) : ℝ := Real.exp (-(R^2) / 2)

/-- Relative radial factor, extended to a real argument for differentiation. -/
def relativeRadial (r : ℝ) : ℝ := Real.exp (-(r^2) / 8) * (1 + r / 2)

private theorem gaussian_hasDerivAt (c x : ℝ) :
    HasDerivAt (gaussian c) (2 * c * x * gaussian c x) x := by
  have h := (((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul c).exp
  convert h using 1
  · ext y
    simp [gaussian, pow_two]
  · simp [gaussian, pow_two]
    ring

private theorem gaussian_second (c x : ℝ) :
    deriv (deriv (gaussian c)) x = (2*c + (2*c*x)^2) * gaussian c x := by
  have hfun : deriv (gaussian c) = fun y => 2*c*y * gaussian c y :=
    funext fun y => (gaussian_hasDerivAt c y).deriv
  rw [hfun]
  have h := (((hasDerivAt_id x).const_mul (2*c)).mul (gaussian_hasDerivAt c x)).deriv
  convert h using 1
  simp
  ring

private theorem center_eq_gaussian : centerRadial = gaussian (-(1/2 : ℝ)) := by
  funext x
  unfold centerRadial gaussian
  congr 1
  ring

private theorem relative_eq_gaussian : relativeRadial =
    fun x => gaussian (-(1/8 : ℝ)) x * (1 + x/2) := by
  funext x
  unfold relativeRadial gaussian
  rw [show -(x^2)/8 = -(1/8 : ℝ)*x^2 by ring]

private def relativeSlopePoly (x : ℝ) : ℝ := 1/2 - x/4 - x^2/8

private theorem relative_hasDerivAt (x : ℝ) :
    HasDerivAt relativeRadial (gaussian (-(1/8 : ℝ)) x * relativeSlopePoly x) x := by
  rw [relative_eq_gaussian]
  have h := (gaussian_hasDerivAt (-(1/8 : ℝ)) x).mul
    (((hasDerivAt_id x).div_const 2).const_add (1 : ℝ))
  convert h using 1
  simp [relativeSlopePoly]
  ring

private theorem relativeSlopePoly_hasDerivAt (x : ℝ) :
    HasDerivAt relativeSlopePoly (-(1/4 : ℝ) - x/4) x := by
  have h := ((hasDerivAt_const x (1/2 : ℝ)).sub ((hasDerivAt_id x).div_const 4)).sub
    (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 8)
  convert h using 1
  · ext y
    simp [relativeSlopePoly, pow_two]
  · simp
    ring

private theorem relative_second (x : ℝ) :
    deriv (deriv relativeRadial) x = gaussian (-(1/8 : ℝ)) x *
      ((-x/4) * relativeSlopePoly x - 1/4 - x/4) := by
  have hfun : deriv relativeRadial = fun y => gaussian (-(1/8 : ℝ)) y * relativeSlopePoly y :=
    funext fun y => (relative_hasDerivAt y).deriv
  rw [hfun]
  have h := ((gaussian_hasDerivAt (-(1/8 : ℝ)) x).mul (relativeSlopePoly_hasDerivAt x)).deriv
  convert h using 1
  ring

/-- Radial center-of-mass Schrödinger equation with energy 3/4 Hartree. -/
theorem center_radial_ode {R : ℝ} (hR : 0 < R) :
    -(1/4 : ℝ) * (deriv (deriv centerRadial) R + 2/R * deriv centerRadial R) +
      R^2/4 * centerRadial R = 3/4 * centerRadial R := by
  rw [center_eq_gaussian, gaussian_second, (gaussian_hasDerivAt _ _).deriv]
  field_simp [hR.ne']
  ring

/-- Radial relative-coordinate Schrödinger equation with energy 5/4 Hartree.
The potential includes the exact interelectronic Coulomb term 1/r. -/
theorem relative_radial_ode {r : ℝ} (hr : 0 < r) :
    -(deriv (deriv relativeRadial) r + 2/r * deriv relativeRadial r) +
      (r^2/16 + 1/r) * relativeRadial r = 5/4 * relativeRadial r := by
  rw [relative_second, (relative_hasDerivAt _).deriv, relative_eq_gaussian]
  unfold relativeSlopePoly
  field_simp [hr.ne']
  ring

/-- The two separated operators, acting on their product at positive radii,
give total energy 2 Hartree. -/
theorem separated_radial_equation {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    (-(1/4 : ℝ) * (deriv (deriv centerRadial) R + 2/R * deriv centerRadial R) +
        R^2/4 * centerRadial R) * relativeRadial r +
      centerRadial R * (-(deriv (deriv relativeRadial) r + 2/r * deriv relativeRadial r) +
        (r^2/16 + 1/r) * relativeRadial r) = 2 * (centerRadial R * relativeRadial r) := by
  rw [center_radial_ode hR, relative_radial_ode hr]
  ring

/-- Electron–electron coalescence: the right radial derivative is half the value at zero. -/
theorem relative_radial_cusp :
    HasDerivWithinAt relativeRadial (relativeRadial 0 / 2) (Set.Ici 0) 0 := by
  simpa [relativeRadial, gaussian, relativeSlopePoly] using (relative_hasDerivAt 0).hasDerivWithinAt
    (s := Set.Ici 0)

end ElectronicModels.Hooke
