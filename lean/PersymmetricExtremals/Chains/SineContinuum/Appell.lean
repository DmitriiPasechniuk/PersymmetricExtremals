import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace PersymmetricExtremals.Chains.SineContinuum

open Filter Set Real
open scoped Topology

noncomputable section

private theorem locally_eq_on_axis {f g : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (h : ∀ x > 0, f x = g x) : f =ᶠ[𝓝 u] g :=
  (show ∀ᶠ x in 𝓝 u, 0 < x from Ioi_mem_nhds hu).mono h

/-- Two differentiations in the open imaginary-axis coordinate. -/
def AxisDifferentiable₂ (f : ℝ → ℝ) : Prop :=
  ∀ u > 0, DifferentiableAt ℝ f u ∧ DifferentiableAt ℝ (deriv f) u

/-- Three differentiations in the open imaginary-axis coordinate. -/
def AxisDifferentiable₃ (f : ℝ → ℝ) : Prop :=
  ∀ u > 0, DifferentiableAt ℝ f u ∧ DifferentiableAt ℝ (deriv f) u ∧
    DifferentiableAt ℝ (deriv (deriv f)) u

/-- The second order differential equation in the Appell calculation. -/
def AxisSecondOrderEquation (r f : ℝ → ℝ) : Prop :=
  ∀ u > 0, DifferentiableAt ℝ f u ∧ HasDerivAt (deriv f) (r u * f u) u

private theorem product_first {f g : ℝ → ℝ} {u : ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    deriv (fun x => f x * g x) u = deriv f u * g u + f u * deriv g u := by
  change deriv (f * g) u = _
  rw [(hf.hasDerivAt.mul hg.hasDerivAt).deriv]

private theorem product_hasDerivAt_first {f g : ℝ → ℝ} (hf : AxisDifferentiable₂ f)
    (hg : AxisDifferentiable₂ g) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv (fun x => f x * g x))
      ((deriv (deriv f) u * g u + deriv f u * deriv g u) +
        (deriv f u * deriv g u + f u * deriv (deriv g) u)) u := by
  have H := (((hf u hu).2.hasDerivAt.mul (hg u hu).1.hasDerivAt).add
    ((hf u hu).1.hasDerivAt.mul (hg u hu).2.hasDerivAt))
  have E : deriv (fun x => f x * g x) =ᶠ[𝓝 u] fun x => deriv f x * g x + f x * deriv g x :=
    locally_eq_on_axis hu fun x hx => product_first (hf x hx).1 (hg x hx).1
  exact H.congr_of_eventuallyEq E

/-- The first two product rules, written with ordinary derivatives. -/
theorem axis_product_first_second {f g : ℝ → ℝ} (hf : AxisDifferentiable₂ f)
    (hg : AxisDifferentiable₂ g) {u : ℝ} (hu : 0 < u) :
    deriv (fun x => f x * g x) u = deriv f u * g u + f u * deriv g u ∧
    deriv (deriv (fun x => f x * g x)) u =
      deriv (deriv f) u * g u + 2 * deriv f u * deriv g u + f u * deriv (deriv g) u := by
  refine ⟨product_first (hf u hu).1 (hg u hu).1, ?_⟩
  rw [(product_hasDerivAt_first hf hg hu).deriv]
  ring

private theorem product_hasDerivAt_second {f g : ℝ → ℝ} (hf : AxisDifferentiable₃ f)
    (hg : AxisDifferentiable₃ g) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv (deriv (fun x => f x * g x)))
      (deriv (deriv (deriv f)) u * g u
        + 3 * deriv (deriv f) u * deriv g u
        + 3 * deriv f u * deriv (deriv g) u
        + f u * deriv (deriv (deriv g)) u) u := by
  obtain ⟨hfu, hf₁, hf₂⟩ := hf u hu
  obtain ⟨hgu, hg₁, hg₂⟩ := hg u hu
  have H := ((hf₂.hasDerivAt.mul hgu.hasDerivAt).add
    ((hf₁.hasDerivAt.mul hg₁.hasDerivAt).const_mul 2)).add (hfu.hasDerivAt.mul hg₂.hasDerivAt)
  have E : deriv (deriv (fun x => f x * g x)) =ᶠ[𝓝 u] fun x =>
      deriv (deriv f) x * g x + 2 * (deriv f x * deriv g x) + f x * deriv (deriv g) x :=
    locally_eq_on_axis hu fun x hx => by
      rw [(axis_product_first_second (fun x hx => ⟨(hf x hx).1, (hf x hx).2.1⟩)
        (fun x hx => ⟨(hg x hx).1, (hg x hx).2.1⟩) hx).2]
      ring
  convert H.congr_of_eventuallyEq E using 1
  ring

theorem axis_product_differentiable₃ {f g : ℝ → ℝ} (hf : AxisDifferentiable₃ f)
    (hg : AxisDifferentiable₃ g) : AxisDifferentiable₃ (fun x => f x * g x) :=
  fun u hu => ⟨(hf u hu).1.mul (hg u hu).1,
    (product_hasDerivAt_first (fun x hx => ⟨(hf x hx).1, (hf x hx).2.1⟩)
      (fun x hx => ⟨(hg x hx).1, (hg x hx).2.1⟩) hu).differentiableAt,
    (product_hasDerivAt_second hf hg hu).differentiableAt⟩

theorem axis_ode_differentiable₃ {r f : ℝ → ℝ}
    (hr : ∀ u > 0, DifferentiableAt ℝ r u) (hf : AxisSecondOrderEquation r f) :
    AxisDifferentiable₃ f := by
  intro u hu
  have E : deriv (deriv f) =ᶠ[𝓝 u] fun x => r x * f x :=
    locally_eq_on_axis hu fun x hx => (hf x hx).2.deriv
  exact ⟨(hf u hu).1, (hf u hu).2.differentiableAt,
    ((hr u hu).mul (hf u hu).1).congr_of_eventuallyEq E⟩

/-- Leibniz differentiations of a product of two solutions of the same ODE. -/
theorem appell_product_derivations {r f g : ℝ → ℝ} (hr : ∀ u > 0, DifferentiableAt ℝ r u)
    (hf : AxisSecondOrderEquation r f) (hg : AxisSecondOrderEquation r g)
    {u : ℝ} (hu : 0 < u) :
    let w : ℝ → ℝ := fun x => f x * g x
    deriv (deriv w) u = 2 * r u * w u + 2 * deriv f u * deriv g u ∧
    deriv (deriv (deriv w)) u =
      2 * deriv r u * w u + 2 * r u * deriv w u + 2 * r u * (deriv f u * g u + f u * deriv g u) := by
  intro w
  have H (x : ℝ) (hx : 0 < x) : deriv (deriv w) x = 2 * r x * w x + 2 * deriv f x * deriv g x := by
    have hh := (axis_product_first_second
      (fun v hv => ⟨(hf v hv).1, (hf v hv).2.differentiableAt⟩)
      (fun v hv => ⟨(hg v hv).1, (hg v hv).2.differentiableAt⟩) hx).2
    change deriv (deriv w) x = _ at hh
    rw [hh, (hf x hx).2.deriv, (hg x hx).2.deriv]
    dsimp [w]
    ring
  refine ⟨H u hu, ?_⟩
  have hw : DifferentiableAt ℝ w u := (hf u hu).1.mul (hg u hu).1
  have h := (((hr u hu).hasDerivAt.mul hw.hasDerivAt).const_mul 2).add
    (((hf u hu).2.mul (hg u hu).2).const_mul 2)
  have E : deriv (deriv w) =ᶠ[𝓝 u] fun x => 2 * (r x * w x) + 2 * (deriv f x * deriv g x) :=
    locally_eq_on_axis hu fun x hx => by rw [H x hx]; ring
  rw [(h.congr_of_eventuallyEq E).deriv]
  dsimp [w]
  ring

/-- Appell's third order equation for a product of solutions. -/
theorem appell_equation {r f g : ℝ → ℝ} (hr : ∀ u > 0, DifferentiableAt ℝ r u)
    (hf : AxisSecondOrderEquation r f) (hg : AxisSecondOrderEquation r g)
    {u : ℝ} (hu : 0 < u) :
    let w : ℝ → ℝ := fun x => f x * g x
    deriv (deriv (deriv w)) u - 4 * r u * deriv w u - 2 * deriv r u * w u = 0 := by
  intro w
  rw [(appell_product_derivations hr hf hg hu).2, product_first (hf u hu).1 (hg u hu).1]
  ring

/-- The hyperbolic potential of the transformed Legendre and zero-mode equations. -/
def axisPotential (u : ℝ) : ℝ := -1 / (4 * sinh u ^ 2)

theorem axisPotential_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt axisPotential (cosh u / (2 * sinh u ^ 3)) u := by
  have hs := (sinh_pos_iff.mpr hu).ne'
  have h := (hasDerivAt_const u (-1 : ℝ)).div (((hasDerivAt_sinh u).pow 2).const_mul 4)
    (show 4 * sinh u ^ 2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))
  have h' : HasDerivAt axisPotential _ u := h
  convert h' using 1
  simp only [Pi.pow_apply]
  norm_num
  field_simp [hs]
  ring

/-- The third-order differential expression of §6.1. -/
def axisThirdOrder (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  deriv (deriv (deriv f)) u + deriv f u / sinh u ^ 2 -
    cosh u * f u / sinh u ^ 3

/-- Apply Appell's rule to the shifted hyperbolic potential. -/
theorem axisThirdOrder_ode_product (c : ℝ) {f g : ℝ → ℝ}
    (hf : AxisSecondOrderEquation (fun u => c + axisPotential u) f)
    (hg : AxisSecondOrderEquation (fun u => c + axisPotential u) g) {u : ℝ} (hu : 0 < u) :
    axisThirdOrder (fun x => f x * g x) u = 4 * c * deriv (fun x => f x * g x) u := by
  have hder (x : ℝ) (hx : 0 < x) := (axisPotential_hasDerivAt hx).const_add c
  have h := appell_equation (fun x hx => (hder x hx).differentiableAt) hf hg hu
  dsimp only at h
  rw [(hder u hu).deriv] at h
  unfold axisThirdOrder
  have H (z w : ℝ) :
      4 * (c + axisPotential u) * z + 2 * (cosh u / (2 * sinh u ^ 3)) * w =
        4 * c * z - z / sinh u ^ 2 + cosh u * w / sinh u ^ 3 := by
    unfold axisPotential
    field_simp [(sinh_pos_iff.mpr hu).ne']
    ring
  rw [sub_sub, H] at h
  linarith

/-- The product rule for the third-order expression in Appendix B.1. -/
theorem axisThirdOrder_product {f g : ℝ → ℝ} (hf : AxisDifferentiable₃ f)
    (hg : AxisDifferentiable₃ g) {u : ℝ} (hu : 0 < u) :
    axisThirdOrder (fun x => f x * g x) u =
      g u * axisThirdOrder f u + f u * axisThirdOrder g u +
        3 * deriv (fun x => deriv f x * deriv g x) u + cosh u * (f u * g u) / sinh u ^ 3 := by
  simp only [axisThirdOrder, product_first (hf u hu).1 (hg u hu).1,
    product_first (hf u hu).2.1 (hg u hu).2.1, (product_hasDerivAt_second hf hg hu).deriv]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
