import PersymmetricExtremals.Chains.SineContinuum.LegendrePolynomials
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial

/-! Orthogonality of the shifted Legendre polynomials, obtained from their Sturm equation and a
boundary flux that vanishes at both ends.
Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Polynomial Set Real MeasureTheory
set_option backward.isDefEq.respectTransparency false

/-- The value `P̃_n(x)` of the shifted Legendre polynomial.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
def legendreValue (n : ℕ) (x : ℝ) : ℝ := (shifted n).eval x
/-- The Wronskian flux `(x - x²)(P̃_n' P̃_j - P̃_n P̃_j')`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
def legendreFlux (n j : ℕ) : Polynomial ℝ :=
  (X-X^2)*((shifted n).derivative*shifted j-shifted n*(shifted j).derivative)

/-- The Green identity for the operator `p ↦ ((x - x²) p')'`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem polynomial_green_identity (p q : Polynomial ℝ) :
    ((X-X^2)*(p.derivative*q-p*q.derivative)).derivative=
      ((X-X^2)*p.derivative).derivative*q-p*((X-X^2)*q.derivative).derivative := by
  simp only [derivative_mul,derivative_sub]
  ring

/-- The derivative of the Wronskian flux is `(j(j+1) - n(n+1)) P̃_n P̃_j`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem legendreFlux_derivative (n j : ℕ) :
    (legendreFlux n j).derivative=
      C ((j:ℝ)*(j+1)-(n:ℝ)*(n+1))*shifted n*shifted j := by
  have hn := eq_neg_of_add_eq_zero_left (shifted_sturm n)
  have hj := eq_neg_of_add_eq_zero_left (shifted_sturm j)
  rw [legendreFlux,polynomial_green_identity,hn,hj,map_sub]
  ring

/-- The bound `StrictMono (fun n : ℕ => (n:ℝ)*(n+1))`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem shifted_eigenvalue_strictMono : StrictMono (fun n : ℕ => (n:ℝ)*(n+1)) := by
  intro n j hnj
  have h : (n:ℝ) < j := by exact_mod_cast hnj
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Orthogonality of the shifted Legendre polynomials, obtained from their Sturm equation
and a boundary flux that vanishes at both ends.

The identity `(∫ x in (0:ℝ)..1, legendreValue n x*legendreValue j x)=0`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem legendre_orthogonal {n j : ℕ} (hnj : n ≠ j) :
    (∫ x in (0:ℝ)..1, legendreValue n x*legendreValue j x)=0 := by
  let P := legendreFlux n j
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => P.hasDerivAt x)
    (P.derivative.continuous.intervalIntegrable (μ := volume) 0 1)
  have h0 : P.eval 0=0 := by simp [P,legendreFlux]
  have h1 : P.eval 1=0 := by simp [P,legendreFlux]
  rw [h0,h1,sub_self] at hi
  have he : (fun x => P.derivative.eval x)=
      (fun x => ((j:ℝ)*(j+1)-(n:ℝ)*(n+1))*(legendreValue n x*legendreValue j x)) := by
    funext x
    rw [show P=legendreFlux n j from rfl,legendreFlux_derivative]
    simp only [eval_mul,eval_C,legendreValue]
    ring
  rw [he,intervalIntegral.integral_const_mul] at hi
  have hc : (j:ℝ)*(j+1)-(n:ℝ)*(n+1) ≠ 0 := by
    intro hz
    exact hnj (shifted_eigenvalue_strictMono.injective (sub_eq_zero.mp hz).symm)
  exact (mul_eq_zero.mp hi).resolve_left hc

/-- The derivative of `z ↦ P̃_n((1 - z)/2)`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
def legendre₁ (n : ℕ) (z : ℝ) : ℝ := (-1/2)*(shifted n).derivative.eval ((1-z)/2)
/-- The second derivative of `z ↦ P̃_n((1 - z)/2)`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
def legendre₂ (n : ℕ) (z : ℝ) : ℝ := (1/4)*(shifted n).derivative.derivative.eval ((1-z)/2)

/-- The derivative `HasDerivAt (legendre n) (legendre₁ n z) z`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem legendre_derivative (n : ℕ) (z : ℝ) : HasDerivAt (legendre n) (legendre₁ n z) z := by
  have hc := ((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)).div_const 2
  have hd := ((shifted n).hasDerivAt ((1-z)/2)).comp z hc
  convert hd using 1
  · funext x; rfl
  · dsimp [legendre₁]; ring

/-- The derivative `HasDerivAt (legendre₁ n) (legendre₂ n z) z`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem legendre₁_derivative (n : ℕ) (z : ℝ) : HasDerivAt (legendre₁ n) (legendre₂ n z) z := by
  have hc := ((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)).div_const 2
  have hd := (((shifted n).derivative.hasDerivAt ((1-z)/2)).comp z hc).const_mul (-1/2:ℝ)
  convert hd using 1
  · funext x; rfl
  · dsimp [legendre₂]; ring

/-- The identity `(1-z^2)*legendre₂ n z-2*z*legendre₁ n z+(n:ℝ)*(n+1)*legendre n z=0`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem legendre_ode (n : ℕ) (z : ℝ) :
    (1-z^2)*legendre₂ n z-2*z*legendre₁ n z+(n:ℝ)*(n+1)*legendre n z=0 := by
  have h := shifted_ode n ((1-z)/2)
  dsimp [legendre,legendre₁,legendre₂]
  linear_combination h

end
end PersymmetricExtremals.Chains.SineContinuum
