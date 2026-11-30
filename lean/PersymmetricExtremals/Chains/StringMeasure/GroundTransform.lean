import PersymmetricExtremals.Chains.GroundState.StringDensity

namespace PersymmetricExtremals.Chains.StringMeasure

open GroundState MeasureTheory

noncomputable section

variable (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

include hc in
theorem uMinus_sq_eq (x : ℝ) :
    uMinus m hm x ^ 2 = proportionality m hm * groundProduct m hm x := by
  obtain ⟨_, _, _, _, h, _⟩ := normalized_ground_solutions m hm hc
  unfold groundProduct
  calc
    _ = uMinus m hm x * (proportionality m hm * uPlus m hm x) := by rw [← h x, pow_two]
    _ = _ := by ring

include hc in
theorem coordinate_hasDerivAt_ground (x : ℝ) :
    HasDerivAt (coordinate m hm) (proportionality m hm / uMinus m hm x^2) x := by
  have hB := (normalized_ground_solutions m hm hc).2.2.2.1
  rw [uMinus_sq_eq m hm hc, div_mul_eq_div_div, div_self hB.ne', one_div]
  exact coordinate_hasDerivAt m hm hc x

/-- Multiplication by the ground state after the string change of coordinates. -/
def transform (f : ℝ → ℝ) (x : ℝ) : ℝ := uMinus m hm x * f (coordinate m hm x)

include hc in
/-- Ground-state substitution for a twice differentiable test function. The
differentiation of the ground state itself holds almost everywhere. -/
theorem transform_second_derivative (f : ℝ → ℝ)
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f)) :
    ∀ᵐ x, HasDerivAt (deriv (transform m hm f))
      ((1-coupling m * m.value x) * transform m hm f x +
        (proportionality m hm)^2 / (uMinus m hm x)^3 *
          deriv (deriv f) (coordinate m hm x)) x := by
  let u := uMinus m hm
  let B := proportionality m hm
  let y := coordinate m hm
  have hp (x : ℝ) : 0 < u x := ((normalized_ground_solutions m hm hc).2.2.1 x).1
  obtain ⟨d, hd, _, hdae⟩ := (normalized_ground_solutions m hm hc).1.derivative
  have hy (x : ℝ) : HasDerivAt y (B/u x^2) x :=
    coordinate_hasDerivAt_ground m hm hc x
  have hfY (x : ℝ) : HasDerivAt (fun x => f (y x)) (deriv f (y x) * (B/u x^2)) x :=
    (hf (y x)).hasDerivAt.comp x (hy x)
  have hderiv : deriv (transform m hm f) =
      fun x => d x*f (y x) + (B/u x)*deriv f (y x) := by
    funext x
    have h : HasDerivAt (transform m hm f)
        (d x * f (y x) + u x * (deriv f (y x) * (B / u x^2))) x :=
      (hd x).mul (hfY x)
    rw [h.deriv]
    field_simp [(hp x).ne']
  rw [hderiv]
  filter_upwards [hdae] with x hx
  have h₁ := hx.mul (hfY x)
  have h₂ := (hasDerivAt_const x B).div (hd x) (hp x).ne'
  have h₃ := (hf' (y x)).hasDerivAt.comp x (hy x)
  have H := h₁.add (h₂.mul h₃)
  apply H.congr_deriv
  change (1-coupling m * m.value x)*u x*f (y x) +
      d x*(deriv f (y x)*(B/u x^2)) +
      ((0*u x-B*d x)/u x^2*deriv f (y x) +
        (B/u x)*(deriv (deriv f) (y x)*(B/u x^2))) = _
  unfold transform
  change _ = (1-coupling m * m.value x)*(u x*f (y x)) +
    B^2/u x^3*deriv (deriv f) (y x)
  field_simp [(hp x).ne']
  ring

end
end PersymmetricExtremals.Chains.StringMeasure
