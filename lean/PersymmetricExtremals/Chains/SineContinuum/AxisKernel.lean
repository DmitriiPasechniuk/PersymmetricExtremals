import PersymmetricExtremals.Chains.SineContinuum.AxisMode

namespace PersymmetricExtremals.Chains.SineContinuum

open Filter Set Real
open scoped Topology

noncomputable section

private theorem axisLinearCombination {f g : ℝ → ℝ} (hf : AxisDifferentiable₃ f)
    (hg : AxisDifferentiable₃ g) (c d : ℝ) :
    let w : ℝ → ℝ := fun x => c * f x + d * g x
    AxisDifferentiable₃ w ∧
      ∀ u > 0, deriv w u = c * deriv f u + d * deriv g u ∧
        axisThirdOrder w u = c * axisThirdOrder f u + d * axisThirdOrder g u := by
  intro w
  have h₀ (u : ℝ) (hu : 0 < u) :
      HasDerivAt w (c * deriv f u + d * deriv g u) u :=
    (((hf u hu).1.hasDerivAt).const_mul c).add (((hg u hu).1.hasDerivAt).const_mul d)
  have h₁ (u : ℝ) (hu : 0 < u) :
      HasDerivAt (deriv w) (c * deriv (deriv f) u + d * deriv (deriv g) u) u := by
    have E : deriv w =ᶠ[𝓝 u] fun x => c * deriv f x + d * deriv g x :=
      (show ∀ᶠ x in 𝓝 u, 0 < x from Ioi_mem_nhds hu).mono (fun x hx => (h₀ x hx).deriv)
    exact ((((hf u hu).2.1.hasDerivAt).const_mul c).add
      (((hg u hu).2.1.hasDerivAt).const_mul d)).congr_of_eventuallyEq E
  have h₂ (u : ℝ) (hu : 0 < u) :
      HasDerivAt (deriv (deriv w)) (c * deriv (deriv (deriv f)) u + d * deriv (deriv (deriv g)) u) u := by
    have E : deriv (deriv w) =ᶠ[𝓝 u] fun x => c * deriv (deriv f) x + d * deriv (deriv g) x :=
      (show ∀ᶠ x in 𝓝 u, 0 < x from Ioi_mem_nhds hu).mono (fun x hx => (h₁ x hx).deriv)
    exact ((((hf u hu).2.2.hasDerivAt).const_mul c).add
      (((hg u hu).2.2.hasDerivAt).const_mul d)).congr_of_eventuallyEq E
  refine ⟨fun u hu => ⟨(h₀ u hu).differentiableAt, (h₁ u hu).differentiableAt,
    (h₂ u hu).differentiableAt⟩, fun u hu => ⟨(h₀ u hu).deriv, ?_⟩⟩
  unfold axisThirdOrder
  rw [(h₀ u hu).deriv, (h₂ u hu).deriv]
  dsimp [w]
  ring

/-- The auxiliary derivative product from the proof of the formula for `Ξ₀`. -/
def axisU (u : ℝ) : ℝ := deriv axisAOne u * (deriv axisATwo u - deriv axisAOne u)

/-- The first kernel of §6.1. -/
def axisXiZero (u : ℝ) : ℝ := -axisThirdOrder axisR u

/-- The shifted kernel of §6.1. -/
def axisXiOne (u : ℝ) : ℝ := axisXiZero u + 2 * deriv axisR u

/-- The two factors of the kernel product obey the same third-order equation,
and their derivative product is one quarter of the auxiliary function. -/
theorem axisKernel_factors :
    let b := fun x => (axisATwo x - axisAOne x) / 4
    AxisDifferentiable₃ b ∧ axisR = (fun x => axisAOne x * b x) ∧
      ∀ u > 0, axisThirdOrder axisAOne u = 0 ∧ axisThirdOrder b u = 0 ∧
        4 * (deriv axisAOne u * deriv b u) = axisU u := by
  let b (x : ℝ) := (1/4 : ℝ) * axisATwo x + (-(1/4) : ℝ) * axisAOne x
  have heq : (fun x => (axisATwo x - axisAOne x) / 4) = b := by
    funext x
    dsimp [b]
    ring
  have h₁ : AxisDifferentiable₃ axisAOne := axisSquare_differentiable₃ axisPsiOne_secondOrder
  have h₂ : AxisDifferentiable₃ axisATwo := axisSquare_differentiable₃ axisPsiTwo_secondOrder
  have hb : AxisDifferentiable₃ b ∧ ∀ x > 0,
      deriv b x = (1/4 : ℝ) * deriv axisATwo x + (-(1/4) : ℝ) * deriv axisAOne x ∧
      axisThirdOrder b x = (1/4 : ℝ) * axisThirdOrder axisATwo x + (-(1/4) : ℝ) * axisThirdOrder axisAOne x :=
    axisLinearCombination h₂ h₁ _ _
  dsimp only
  rw [heq]
  refine ⟨hb.1, ?_, ?_⟩
  · funext x
    unfold axisR
    ring
  · intro u hu
    have hV := axisA_thirdOrder hu
    refine ⟨hV.1, ?_, ?_⟩
    · rw [(hb.2 u hu).2, hV.1, hV.2]
      ring
    · rw [(hb.2 u hu).1]
      unfold axisU
      ring

/-- The specific product rule for the two squared zero modes, with the printed coefficients. -/
theorem axisXiZero_formula {u : ℝ} (hu : 0 < u) :
    axisXiZero u = -(3 / 4) * deriv axisU u - cosh u / sinh u ^ 3 * axisR u := by
  let b := fun x => (axisATwo x - axisAOne x) / 4
  have ⟨hb, hR, hV⟩ := axisKernel_factors
  have hU : (fun x => deriv axisAOne x * deriv b x) =ᶠ[𝓝 u] fun x => (1/4 : ℝ) * axisU x :=
    (show ∀ᶠ x in 𝓝 u, 0 < x from Ioi_mem_nhds hu).mono fun x hx => by
      change deriv axisAOne x * deriv b x = (1/4 : ℝ) * axisU x
      linear_combination (1/4 : ℝ) * (hV x hx).2.2
  have h₁ : AxisDifferentiable₃ axisAOne := axisSquare_differentiable₃ axisPsiOne_secondOrder
  have h₂ : AxisDifferentiable₃ axisATwo := axisSquare_differentiable₃ axisPsiTwo_secondOrder
  have hdU : DifferentiableAt ℝ axisU u :=
    (h₁ u hu).2.1.mul ((h₂ u hu).2.1.sub (h₁ u hu).2.1)
  change -axisThirdOrder axisR u = _
  rw [hR, axisThirdOrder_product h₁ hb hu, (hV u hu).1, (hV u hu).2.1,
    hU.deriv_eq, deriv_const_mul _ hdU]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
