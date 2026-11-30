import PersymmetricExtremals.Chains.SineContinuum.LegendreOrthogonality
import PersymmetricExtremals.Chains.SineContinuum.Profiles

/-! The sine--Legendre functions solve the singular equation with the printed eigenvalues.
Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Real Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The normalized sine--Legendre functions `υ_n`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
def upsilon (n : ℕ) (t : ℝ) : ℝ :=
  √(π*((n:ℝ)+1/2))*PersymmetricExtremals.Operators.SineJacobi.profileWeight t*legendre n (cos (π*t))
/-- The eigenvalue `μ_n = π² (n + 1/2)²`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
def mu (n : ℕ) : ℝ := π^2*((n:ℝ)+1/2)^2

/-- The first derivative of `υ_n`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
def upsilon₁ (n : ℕ) (t : ℝ) : ℝ := √(π*((n:ℝ)+1/2))*
  (PersymmetricExtremals.Operators.SineJacobi.profileWeight₁ t*legendre n (cos (π*t))+
    PersymmetricExtremals.Operators.SineJacobi.profileWeight t*legendre₁ n (cos (π*t))*(-π*sin (π*t)))
/-- The second derivative of `υ_n`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
def upsilon₂ (n : ℕ) (t : ℝ) : ℝ := √(π*((n:ℝ)+1/2))*
  (PersymmetricExtremals.Operators.SineJacobi.profileWeight₂ t*legendre n (cos (π*t))+
    2*PersymmetricExtremals.Operators.SineJacobi.profileWeight₁ t*legendre₁ n (cos (π*t))*(-π*sin (π*t))+
    PersymmetricExtremals.Operators.SineJacobi.profileWeight t*(legendre₂ n (cos (π*t))*(-π*sin (π*t))^2+
      legendre₁ n (cos (π*t))*(-π^2*cos (π*t))))

/-- The derivative `HasDerivAt (upsilon n) (upsilon₁ n t) t`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem upsilon_derivative (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (upsilon n) (upsilon₁ n t) t := by
  have hz := ((hasDerivAt_id t).const_mul π).cos
  have hp := (legendre_derivative n (cos (π*t))).comp t hz
  have hd := ((PersymmetricExtremals.Operators.SineJacobi.profileWeight_deriv ht).mul hp).const_mul (√(π*((n:ℝ)+1/2)))
  convert hd using 1
  · funext x; dsimp [upsilon,Function.comp_def]; ring
  · dsimp [upsilon₁]; ring

/-- The derivative `HasDerivAt (upsilon₁ n) (upsilon₂ n t) t`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem upsilon₁_derivative (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (upsilon₁ n) (upsilon₂ n t) t := by
  have hz := ((hasDerivAt_id t).const_mul π).cos
  have hp := (legendre_derivative n (cos (π*t))).comp t hz
  have hp₁ := (legendre₁_derivative n (cos (π*t))).comp t hz
  have hz₁ := (((hasDerivAt_id t).const_mul π).sin).const_mul (-π)
  have hd := (((PersymmetricExtremals.Operators.SineJacobi.profileWeight₁_deriv ht).mul hp).add
    (((PersymmetricExtremals.Operators.SineJacobi.profileWeight_deriv ht).mul hp₁).mul hz₁)).const_mul
      (√(π*((n:ℝ)+1/2)))
  convert hd using 1
  · funext x; dsimp [upsilon₁,Function.comp_def]
  · dsimp [upsilon₂]; ring

/-- The identity `-((-p^2*s/(2*w)-p^2*z^2/(4*w^3))*f+
2*(p*z/(2*w))*f₁*(-p*s)+w*(f₂*(-p*s)^2+f₁*(-p^2*z)))-
p^2/(4*s^2)*(w*f)=p^2*w*((1/4)*f+2*z*f₁-(1-z^2)*f₂)`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
private theorem weight_transform (p s z w f f₁ f₂ : ℝ) (hw : w ≠ 0)
    (hws : w^2=s) (htrig : s^2+z^2=1) :
    -((-p^2*s/(2*w)-p^2*z^2/(4*w^3))*f+
      2*(p*z/(2*w))*f₁*(-p*s)+w*(f₂*(-p*s)^2+f₁*(-p^2*z)))-
      p^2/(4*s^2)*(w*f)=p^2*w*((1/4)*f+2*z*f₁-(1-z^2)*f₂) := by
  have hz : z^2=1-s^2 := by linarith
  rw [hz,← hws]
  field_simp [hw]
  ring

/-- The functions `υ_n` solve the singular equation with the printed eigenvalue `μ_n`.

The identity `-upsilon₂ n t-potential t*upsilon n t=mu n*upsilon n t`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem upsilon_explicit_ode (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    -upsilon₂ n t-potential t*upsilon n t=mu n*upsilon n t := by
  have hw := (PersymmetricExtremals.Operators.SineJacobi.profileWeight_pos ht).ne'
  have hws : PersymmetricExtremals.Operators.SineJacobi.profileWeight t^2=sin (π*t) :=
    sq_sqrt (sqrt_pos.mp (PersymmetricExtremals.Operators.SineJacobi.profileWeight_pos ht)).le
  have ha := weight_transform π (sin (π*t)) (cos (π*t))
    (PersymmetricExtremals.Operators.SineJacobi.profileWeight t) (legendre n (cos (π*t)))
    (legendre₁ n (cos (π*t))) (legendre₂ n (cos (π*t)))
    hw hws (sin_sq_add_cos_sq _)
  have he := legendre_ode n (cos (π*t))
  dsimp [upsilon₂,upsilon,potential,mu,PersymmetricExtremals.Operators.SineJacobi.profileWeight₁,
    PersymmetricExtremals.Operators.SineJacobi.profileWeight₂]
  linear_combination √(π*((n:ℝ)+1/2))*ha-
    √(π*((n:ℝ)+1/2))*π^2*PersymmetricExtremals.Operators.SineJacobi.profileWeight t*he

end
end PersymmetricExtremals.Chains.SineContinuum
