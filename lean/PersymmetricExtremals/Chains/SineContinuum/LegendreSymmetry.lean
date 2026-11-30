import PersymmetricExtremals.Chains.SineContinuum.LegendreEigenfunctions

/-! Legendre Symmetry.
Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Polynomial Real
set_option backward.isDefEq.respectTransparency false

/-- The identity `(shifted n).eval (1-x)=(-1:ℝ)^n*(shifted n).eval x`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem shifted_reflect (n : ℕ) (x : ℝ) :
    (shifted n).eval (1-x)=(-1:ℝ)^n*(shifted n).eval x := by
  have h := Polynomial.shiftedLegendre_eval_symm n (1-x)
  have he (y : ℝ) : aeval y (shiftedLegendre n)=(shifted n).eval y := by
    simp only [shifted,eval_map,aeval_def]
    rfl
  rw [he,he,show (1:ℝ)-(1-x)=x by ring] at h
  exact h

/-- The identity `legendre n (-z)=(-1:ℝ)^n*legendre n z`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem legendre_neg (n : ℕ) (z : ℝ) : legendre n (-z)=(-1:ℝ)^n*legendre n z := by
  have h := shifted_reflect n ((1-z)/2)
  simpa only [legendre,show (1:ℝ)-(1-z)/2=(1-(-z))/2 by ring] using h

/-- The identity `upsilon n (1-t)=(-1:ℝ)^n*upsilon n t`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem upsilon_reflect (n : ℕ) (t : ℝ) : upsilon n (1-t)=(-1:ℝ)^n*upsilon n t := by
  have hs : sin (π*(1-t))=sin (π*t) := by rw [mul_sub,mul_one,sin_pi_sub]
  have hc : cos (π*(1-t))=-cos (π*t) := by rw [mul_sub,mul_one,cos_pi_sub]
  dsimp [upsilon,PersymmetricExtremals.Operators.SineJacobi.profileWeight]
  rw [hs,hc,legendre_neg]
  ring

/-- The identity `upsilon₁ n (1-t)=-(-1:ℝ)^n*upsilon₁ n t`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem upsilon₁_reflect (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    upsilon₁ n (1-t)=-(-1:ℝ)^n*upsilon₁ n t := by
  have hd := (upsilon_derivative n (reflect_mem ht)).comp t
    ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
  have he := (upsilon_derivative n ht).const_mul ((-1:ℝ)^n)
  have hf : (fun x => upsilon n (1-x))=(fun x => (-1:ℝ)^n*upsilon n x) := funext (upsilon_reflect n)
  simp only [Function.comp_def] at hd
  rw [hf] at hd
  have h := hd.unique he
  linarith

end
end PersymmetricExtremals.Chains.SineContinuum
