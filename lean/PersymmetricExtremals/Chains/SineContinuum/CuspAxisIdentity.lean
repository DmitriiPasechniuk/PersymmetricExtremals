import PersymmetricExtremals.Chains.SineContinuum.CuspHalfPlanePrimitive
import PersymmetricExtremals.Chains.SineContinuum.CuspFormFricke
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set Filter
open scoped Topology

/-- Equality on the positive imaginary axis determines a holomorphic function
on the upper half-plane. -/
theorem cuspHalfPlane_eqOn_of_imaginary {f g : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ g z)
    (hEq : ∀ v > 0, f (cuspImaginary v) = g (cuspImaginary v)) :
    Set.EqOn f g {z : ℂ | 0 < z.im} := by
  have hfOn : DifferentiableOn ℂ f {z : ℂ | 0 < z.im} :=
    fun z hz => (hf z hz).differentiableWithinAt
  have hgOn : DifferentiableOn ℂ g {z : ℂ | 0 < z.im} :=
    fun z hz => (hg z hz).differentiableWithinAt
  refine (hfOn.analyticOnNhd cuspHalfPlane_open).eqOn_of_preconnected_of_mem_closure
    (hgOn.analyticOnNhd cuspHalfPlane_open) cuspHalfPlane_convex.isPreconnected
    (z₀:=I) (by simp) ?_
  have hline : Continuous cuspImaginary := by unfold cuspImaginary; fun_prop
  have h : Tendsto cuspImaginary (𝓝[>] (1:ℝ)) (𝓝 I) :=
    by simpa [cuspImaginary] using (hline.tendsto 1).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv₁ : (1:ℝ) < v := hv
  refine ⟨hEq v (zero_lt_one.trans hv₁), ?_⟩
  intro hj
  have hi : cuspImaginary v = I := mem_singleton_iff.mp hj
  have hj' := congrArg Complex.im hi
  simp at hj'
  exact hv₁.ne' hj'

end PersymmetricExtremals.Chains.SineContinuum
