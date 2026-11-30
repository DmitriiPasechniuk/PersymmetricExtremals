import PersymmetricExtremals.Chains.SineContinuum.PeriodAbelRegularity
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalSummationWeight
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology

noncomputable section

theorem spatialAbelParameter_mem {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    profileAbelParameter v∈Ioo (0:ℝ) (1/2) := by
  have hs : 0<sqrt (1-v) := sqrt_pos.2 (sub_pos.mpr hv.2)
  have hsq : (sqrt (1-v))^2=1-v := sq_sqrt (sub_nonneg.mpr hv.2.le)
  have hlt : sqrt (1-v)<1 := by
    by_contra! h
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h 2
    nlinarith only [this,hsq,hv.1]
  unfold profileAbelParameter
  exact ⟨by linarith,by linarith⟩

private theorem spatialAbelProduct_mid_deriv_zero : deriv spatialNormalProduct (1/2)=0 := by
  have hp : (1/2:ℝ)∈Ioo 0 1 := by norm_num
  have h := (spatialNormalF₂_hasDerivAt hp).deriv
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at h
  rw [(spatialNormalProduct_hasDerivAt hp).deriv,h,
    show spatialNormalF₂ (1/2)=hypergeometricF (1/2) by unfold spatialNormalF₂; norm_num]
  ring

private theorem spatialAbelProduct_deriv_differentiableAt_mid :
    DifferentiableAt ℝ (deriv spatialNormalProduct) (1/2) := by
  have hp : (1/2:ℝ)∈Ioo 0 1 := by norm_num
  have hF := spatialNormalF₁_hasDerivAt hp
  have hG := spatialNormalF₂_hasDerivAt hp
  have hF' := (spatialHypergeometric_second_derivatives hp).1
  have hG' := (spatialHypergeometric_second_derivatives hp).2
  have h : HasDerivAt (fun p => deriv hypergeometricF p*spatialNormalF₂ p+
      hypergeometricF p*deriv spatialNormalF₂ p) _ (1/2) := (hF'.mul hG).add (hF.mul hG')
  exact (h.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hp) fun _ hq =>
    (spatialNormalProduct_hasDerivAt hq).deriv)).differentiableAt

/-- The Abel profile slope has a finite left limit at one. -/
theorem spatialAbelPhiSlope_right_limit :
    Tendsto profileAbelPhiSlope (𝓝[<] (1:ℝ))
      (𝓝 ((spatialNormalProduct (1/2))^2/2-
        (1/4)*spatialNormalProduct (1/2)*deriv (deriv spatialNormalProduct) (1/2))) := by
  let q := profileAbelParameter
  let a : ℝ := 1/2
  have ha : a∈Ioo (0:ℝ) 1 := by norm_num [a]
  have hq : Continuous q := by unfold q profileAbelParameter; fun_prop
  have hqa : q 1=a := by simp [q,profileAbelParameter,a]
  have hq₀ : Tendsto q (𝓝[<] (1:ℝ)) (𝓝 a) := by
    simpa only [hqa] using ((hq.continuousAt (x := (1:ℝ))).continuousWithinAt (s := Iio 1)).tendsto
  have hq₁ : Tendsto q (𝓝[<] (1:ℝ)) (𝓝[≠] a) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hq₀,?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hqlt : q v<a := by
      have hs := sqrt_pos.2 (sub_pos.mpr (show v<1 from hv))
      dsimp only [a,q,profileAbelParameter]
      linarith
    exact hqlt.ne
  have hT : Tendsto (fun v => deriv spatialNormalProduct (q v)/(q v-a)) (𝓝[<] (1:ℝ))
      (𝓝 (deriv (deriv spatialNormalProduct) a)) := by
    have h := spatialAbelProduct_deriv_differentiableAt_mid.hasDerivAt.tendsto_slope.comp hq₁
    simpa only [Function.comp_def,slope_def_field,spatialAbelProduct_mid_deriv_zero,sub_zero,a] using h
  have hP : Tendsto (fun v => spatialNormalProduct (q v)) (𝓝[<] (1:ℝ)) (𝓝 (spatialNormalProduct a)) :=
    (spatialNormalProduct_hasDerivAt ha).continuousAt.tendsto.comp hq₀
  have hSqrt : Tendsto sqrt (𝓝[<] (1:ℝ)) (𝓝 1) := by
    simpa only [sqrt_one] using ((continuous_sqrt.continuousAt (x := (1:ℝ))).continuousWithinAt (s := Iio 1)).tendsto
  have hC : Tendsto (fun _ : ℝ => (2:ℝ)) (𝓝[<] (1:ℝ)) (𝓝 2) := tendsto_const_nhds
  have hA := (hP.pow 2).div (hC.mul hSqrt) (by norm_num)
  have hB := ((hSqrt.div_const 4).mul hP).mul hT
  have hLimit : Tendsto (fun v => (spatialNormalProduct (q v))^2/(2*sqrt v)-
      (sqrt v/4)*spatialNormalProduct (q v)*(deriv spatialNormalProduct (q v)/(q v-a)))
      (𝓝[<] (1:ℝ)) (𝓝 ((spatialNormalProduct a)^2/2-
        (1/4)*spatialNormalProduct a*deriv (deriv spatialNormalProduct) a)) := by
    simpa only [mul_one,Pi.div_apply] using hA.sub hB
  refine hLimit.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with v hv
  have hmem := spatialAbelParameter_mem hv
  have hp : q v∈Ioo (0:ℝ) 1 := ⟨hmem.1,hmem.2.trans (by norm_num)⟩
  have hqsub : q v-a= -sqrt (1-v)/2 := by dsimp only [q,a,profileAbelParameter]; ring
  have hF : deriv hypergeometricF (q v)=LegendreForm.parameterFirst (q v) := (spatialNormalF₁_hasDerivAt hp).deriv
  have hG : deriv spatialNormalF₂ (q v)= -LegendreForm.parameterFirst (1-q v) := by
    rw [(spatialNormalF₂_hasDerivAt hp).deriv]
    exact congrArg Neg.neg (spatialNormalF₁_hasDerivAt (reflect_mem hp)).deriv
  rw [hqsub,(spatialNormalProduct_hasDerivAt hp).deriv,hF,hG]
  unfold profileAbelPhiSlope spatialNormalProduct spatialNormalF₂
  dsimp only [q]
  field_simp [(sqrt_pos.2 hv.1).ne',(sqrt_pos.2 (sub_pos.mpr hv.2)).ne']
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
