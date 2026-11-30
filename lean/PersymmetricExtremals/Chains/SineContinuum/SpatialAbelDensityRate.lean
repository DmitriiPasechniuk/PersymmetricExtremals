import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelDensityContinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory Asymptotics
open scoped Topology Asymptotics

noncomputable section

private def spatialAbelLogKernel (t : ℝ) : ℝ := (1-log t)^2/(sqrt t*sqrt (1-t))

private theorem spatialAbelLogKernel_integrable :
    IntegrableOn spatialAbelLogKernel (Ioo (0:ℝ) 1) volume := by
  have hM : Measurable spatialAbelLogKernel :=
    ((measurable_const.sub measurable_log).pow_const 2).div
      (continuous_sqrt.measurable.mul (continuous_sqrt.measurable.comp (measurable_const.sub measurable_id)))
  refine (spatialAbel_beta_envelope_integrable.const_mul 81).mono' hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hT := period_log_square_majorant ht
  rw [Real.norm_of_nonneg (show 0≤spatialAbelLogKernel t by unfold spatialAbelLogKernel; positivity)]
  unfold spatialAbelLogKernel
  calc
    _ ≤ (81*t^(-(1/4):ℝ))/(sqrt t*sqrt (1-t)) := div_le_div_of_nonneg_right hT (by positivity)
    _ = 81*(t^(-(3/4):ℝ)/sqrt (1-t)) := by
      rw [sqrt_eq_rpow]
      calc
        _ = 81*((t^(-(1/4):ℝ)/t^(1/2:ℝ))/sqrt (1-t)) := by ring
        _ = _ := by rw [← rpow_sub ht.1,show -(1/4:ℝ)-1/2=-(3/4:ℝ) by norm_num]

private theorem spatialAbel_rescaled_log_bound {v t : ℝ} (hv : 0<v) (half : v≤1/2)
    (ht : t∈Ioo (0:ℝ) 1) :
    ‖spatialAbelContinuousSlope (v*t)/sqrt (1-t)‖≤
      (252*(1-log v)^2/sqrt v)*spatialAbelLogKernel t := by
  have hhalf : v*t≤1/2 := (mul_le_of_le_one_right hv.le ht.2.le).trans half
  have hm : v*t∈Ioo (0:ℝ) 1 := ⟨mul_pos hv ht.1,hhalf.trans_lt (by norm_num)⟩
  have hV : log v≤0 := log_nonpos hv.le (half.trans (by norm_num))
  have hT : log t≤0 := log_nonpos ht.1.le ht.2.le
  have hl : 1-log (v*t)≤(1-log v)*(1-log t) := by
    rw [log_mul hv.ne' ht.1.ne']
    nlinarith only [mul_nonneg (neg_nonneg.mpr hV) (neg_nonneg.mpr hT)]
  have h₀ : 0≤1-log (v*t) := by have h := log_nonpos hm.1.le hm.2.le; linarith
  have h2 := pow_le_pow_left₀ h₀ hl 2
  rw [spatialAbelContinuousSlope,ite_eq_right hm.2.ne,norm_div,Real.norm_of_nonneg (sqrt_nonneg _)]
  calc
    _ ≤ (252*(1-log (v*t))^2/sqrt (v*t))/sqrt (1-t) :=
      div_le_div_of_nonneg_right (spatialAbelSlope_log_bound hm hhalf) (sqrt_nonneg _)
    _ ≤ (252*((1-log v)*(1-log t))^2/sqrt (v*t))/sqrt (1-t) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (by norm_num)) (sqrt_nonneg _)) (sqrt_nonneg _)
    _ = _ := by rw [sqrt_mul hv.le,mul_pow]; unfold spatialAbelLogKernel; ring

/-- The Abel density has the stated square-root times log-squared order at zero. -/
theorem spatialAbelDensity_log_order :
    profileAbelDensity =O[𝓝[>] (0:ℝ)] fun v : ℝ => sqrt v*(log v)^2 := by
  let C := 252*(∫ t in Ioo (0:ℝ) 1, spatialAbelLogKernel t)
  have hC : 0≤C := mul_nonneg (by norm_num) (integral_nonneg fun _ => by unfold spatialAbelLogKernel; positivity)
  refine IsBigO.of_bound (4*C) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num),
    tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1:ℝ))] with v hv hl
  have hv' : v∈Ioc (0:ℝ) 1 := ⟨hv.1,hv.2.le.trans (by norm_num)⟩
  let f (t : ℝ) := spatialAbelContinuousSlope (v*t)/sqrt (1-t)
  have hF : IntegrableOn f (Ioo (0:ℝ) 1) volume := by
    refine (spatialAbelLogKernel_integrable.const_mul (252*(1-log v)^2/sqrt v)).mono'
      ((spatialAbel_rescaled_integrand_continuousOn hv').aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact spatialAbel_rescaled_log_bound hv.1 hv.2.le ht
  have hE : ‖spatialAbelRescaledConvolution v‖≤C*(1-log v)^2/sqrt v := by
    change ‖∫ t in Ioo (0:ℝ) 1, f t‖≤_
    calc
      _ ≤ ∫ t in Ioo (0:ℝ) 1, ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioo (0:ℝ) 1, (252*(1-log v)^2/sqrt v)*spatialAbelLogKernel t := by
        refine integral_mono_ae hF.norm (spatialAbelLogKernel_integrable.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact spatialAbel_rescaled_log_bound hv.1 hv.2.le ht
      _ = _ := by rw [integral_const_mul]; dsimp only [C]; ring
  have hSqrt : 0<sqrt v := sqrt_pos.2 hv.1
  have hLog : (1-log v)^2≤4*(log v)^2 := by
    have h := pow_le_pow_left₀ (show 0≤1-log v by linarith) (show 1-log v≤2*(-log v) by linarith) 2
    simpa only [mul_pow,neg_sq,show (2:ℝ)^2=4 by norm_num] using h
  have hR : v/sqrt v=sqrt v := (div_eq_iff hSqrt.ne').2 (by nlinarith only [sq_sqrt hv.1.le])
  have hG : 0≤sqrt v*(log v)^2 := mul_nonneg hSqrt.le (sq_nonneg _)
  rw [spatialAbelDensity_rescale hv',norm_mul,Real.norm_of_nonneg hv.1.le,Real.norm_of_nonneg hG]
  calc
    _ ≤ v*(C*(1-log v)^2/sqrt v) := mul_le_mul_of_nonneg_left hE hv.1.le
    _ = (v/sqrt v)*(C*(1-log v)^2) := by ring
    _ = C*sqrt v*(1-log v)^2 := by rw [hR]; ring
    _ ≤ C*sqrt v*(4*(log v)^2) := mul_le_mul_of_nonneg_left hLog (mul_nonneg hC hSqrt.le)
    _ = _ := by ring

end
end PersymmetricExtremals.Chains.SineContinuum
