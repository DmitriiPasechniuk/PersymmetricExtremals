import PersymmetricExtremals.Chains.SineContinuum.AxisLegendreDerivativeBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The boundary identity for the real Appell integrations by parts. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

theorem axisR_differentiable₃ : AxisDifferentiable₃ axisR := by
  obtain ⟨hb,hR,_⟩ := axisKernel_factors
  rw [hR]
  exact axis_product_differentiable₃ (axisSquare_differentiable₃ axisPsiOne_secondOrder) hb

theorem axisLegendreW_differentiable₃ (n : ℕ) : AxisDifferentiable₃ (axisLegendreW n) := by
  have hP (u : ℝ) (hu : 0 < u) :
      DifferentiableAt ℝ (fun x => ((n:ℝ)+1/2)^2+axisPotential x) u :=
    ((axisPotential_hasDerivAt hu).const_add _).differentiableAt
  have h := axis_ode_differentiable₃ hP (axisLegendreMode_secondOrder n)
  change AxisDifferentiable₃ (fun u => axisLegendreMode n u^2)
  simpa only [pow_two] using axis_product_differentiable₃ h h

/-- The boundary expression for the skew-symmetric third-order pairing. -/
def axisAppellBoundary (F G : ℝ → ℝ) (u : ℝ) : ℝ :=
  F u*deriv (deriv G) u-deriv F u*deriv G u+deriv (deriv F) u*G u-
    4*(axisPotential u*F u*G u)

theorem axisAppellBoundary_hasDerivAt {F G : ℝ → ℝ}
    (hF : AxisDifferentiable₃ F) (hG : AxisDifferentiable₃ G) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (axisAppellBoundary F G)
      (F u*axisThirdOrder G u+G u*axisThirdOrder F u) u := by
  obtain ⟨hf₀,hf₁,hf₂⟩ := hF u hu
  obtain ⟨hg₀,hg₁,hg₂⟩ := hG u hu
  have hA := hf₀.hasDerivAt.mul hg₂.hasDerivAt
  have hB := hf₁.hasDerivAt.mul hg₁.hasDerivAt
  have hC := hf₂.hasDerivAt.mul hg₀.hasDerivAt
  have hP := (((axisPotential_hasDerivAt hu).mul hf₀.hasDerivAt).mul hg₀.hasDerivAt).const_mul 4
  have h : HasDerivAt (axisAppellBoundary F G) _ u := ((hA.sub hB).add hC).sub hP
  convert h using 1
  simp only [Pi.mul_apply]
  unfold axisThirdOrder axisPotential
  field_simp [(sinh_pos_iff.mpr hu).ne']
  ring

private theorem integral_Ioi_zero_of_primitive {F f : ℝ → ℝ}
    (hF : ∀ u > 0, HasDerivAt F (f u) u) (hf : IntegrableOn f (Ioi 0))
    (h₀ : Tendsto F (𝓝[>]0) (𝓝 0)) (hTop : Tendsto F atTop (𝓝 0)) :
    (∫ u in Ioi (0:ℝ), f u) = 0 := by
  have hLimit := hf.continuousWithinAt_Ici_primitive_Ioi.tendsto.mono_left
    (nhdsWithin_mono (0:ℝ) Ioi_subset_Ici_self)
  have hEq : (fun a => ∫ u in Ioi a, f u) =ᶠ[𝓝[>]0] (fun a => -(F a)) := by
    have hpos : ∀ᶠ a in 𝓝[>](0:ℝ), 0 < a := self_mem_nhdsWithin
    filter_upwards [hpos] with a ha
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u hu => hF u (ha.trans_le hu))
      (hf.mono_set (Ioi_subset_Ioi ha.le)) hTop,zero_sub]
  have hz : Tendsto (fun a => -(F a)) (𝓝[>]0) (𝓝 0) := by
    simpa only [neg_zero] using h₀.neg
  exact tendsto_nhds_unique hLimit (hz.congr' hEq.symm)

theorem axisLegendre_pairing_of_endpoint_bounds (n : ℕ)
    (hRW' : IntegrableOn (fun u => axisR u*deriv (axisLegendreW n) u) (Ioi 0))
    (hR'W : IntegrableOn (fun u => deriv axisR u*axisLegendreW n u) (Ioi 0))
    (hXiW : IntegrableOn (fun u => axisXiZero u*axisLegendreW n u) (Ioi 0))
    (hRW₀ : Tendsto (fun u => axisR u*axisLegendreW n u) (𝓝[>]0) (𝓝 0))
    (hRWTop : Tendsto (fun u => axisR u*axisLegendreW n u) atTop (𝓝 0))
    (hB₀ : Tendsto (axisAppellBoundary axisR (axisLegendreW n)) (𝓝[>]0) (𝓝 0))
    (hBTop : Tendsto (axisAppellBoundary axisR (axisLegendreW n)) atTop (𝓝 0)) :
    let ν := (n:ℝ)+1/2
    (∫ u in Ioi (0:ℝ), axisR u*deriv (axisLegendreW n) u) =
      -(∫ u in Ioi (0:ℝ), deriv axisR u*axisLegendreW n u) ∧
    (∫ u in Ioi (0:ℝ), axisR u*axisThirdOrder (axisLegendreW n) u) =
      4*ν^2*(∫ u in Ioi (0:ℝ), axisR u*deriv (axisLegendreW n) u) ∧
    (∫ u in Ioi (0:ℝ), axisR u*axisThirdOrder (axisLegendreW n) u) =
      ∫ u in Ioi (0:ℝ), axisXiZero u*axisLegendreW n u := by
  let W := axisLegendreW n
  let ν := (n:ℝ)+1/2
  have hRW (u : ℝ) (hu : 0 < u) : HasDerivAt (fun t => axisR t*W t)
      (deriv axisR u*W u+axisR u*deriv W u) u :=
    (axisR_differentiable₃ u hu).1.hasDerivAt.mul ((axisLegendreW_differentiable₃ n) u hu).1.hasDerivAt
  have hI := integral_Ioi_zero_of_primitive hRW (hR'W.add hRW') hRW₀ hRWTop
  change (∫ u in Ioi (0:ℝ), deriv axisR u*W u+axisR u*deriv W u) = 0 at hI
  rw [integral_add hR'W hRW'] at hI
  have hA : EqOn (fun u => 4*ν^2*(axisR u*deriv W u)) (fun u => axisR u*axisThirdOrder W u) (Ioi 0) := by
    intro u hu
    change 4*ν^2*(axisR u*deriv W u) = axisR u*axisThirdOrder (axisLegendreW n) u
    rw [axisLegendreW_thirdOrder n hu]
    dsimp [ν]
    ring
  have hVW : IntegrableOn (fun u => axisR u*axisThirdOrder W u) (Ioi 0) := by
    have hScale : IntegrableOn (fun u => 4*ν^2*(axisR u*deriv W u)) (Ioi 0) (volume : Measure ℝ) :=
      hRW'.const_mul (4*ν^2)
    exact hScale.congr_fun hA measurableSet_Ioi
  have hVR : EqOn (fun u => -(axisXiZero u*W u)) (fun u => W u*axisThirdOrder axisR u) (Ioi 0) := by
    intro u _
    unfold axisXiZero
    ring
  have hVRi : IntegrableOn (fun u => W u*axisThirdOrder axisR u) (Ioi 0) :=
    (show IntegrableOn (fun u => -(axisXiZero u*W u)) (Ioi 0) from hXiW.neg).congr_fun hVR measurableSet_Ioi
  have hB := integral_Ioi_zero_of_primitive
    (fun _ hu => axisAppellBoundary_hasDerivAt axisR_differentiable₃ (axisLegendreW_differentiable₃ n) hu)
      (hVW.add hVRi) hB₀ hBTop
  change (∫ u in Ioi (0:ℝ), axisR u*axisThirdOrder W u+W u*axisThirdOrder axisR u) = 0 at hB
  rw [integral_add hVW hVRi,← setIntegral_congr_fun measurableSet_Ioi hVR,integral_neg] at hB
  refine ⟨by linarith only [hI],?_,by linarith only [hB]⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hA,integral_const_mul]

end

end PersymmetricExtremals.Chains.SineContinuum
