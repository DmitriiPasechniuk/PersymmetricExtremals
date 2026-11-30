import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelContinuousSlope
import PersymmetricExtremals.Chains.SineContinuum.PeriodAbelDensityIntegrability
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section

/-- The Abel slope convolution on a fixed integration interval. -/
def spatialAbelRescaledConvolution (v : ℝ) : ℝ :=
  ∫ t in Ioo (0:ℝ) 1, spatialAbelContinuousSlope (v*t)/sqrt (1-t)

private theorem spatialAbel_scaled_mem {v t : ℝ} (hv : v∈Ioc (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    v*t∈Ioo (0:ℝ) 1 := by
  refine ⟨mul_pos hv.1 ht.1,?_⟩
  calc
    _ ≤ 1*t := mul_le_mul_of_nonneg_right hv.2 ht.1.le
    _ < 1 := by simpa only [one_mul] using ht.2

theorem spatialAbelSlopeConvolution_rescale {v : ℝ} (hv : v∈Ioc (0:ℝ) 1) :
    profileAbelSlopeConvolution v = sqrt v*spatialAbelRescaledConvolution v := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := (0:ℝ)) (b := 1) (fun x => deriv profileAbelPhi x/sqrt (v-x)) v
  simp only [mul_zero,mul_one,smul_eq_mul,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at h
  change v*(∫ t in Ioo (0:ℝ) 1, deriv profileAbelPhi (v*t)/sqrt (v-v*t))=profileAbelSlopeConvolution v at h
  have hs : 0<sqrt v := sqrt_pos.2 hv.1
  have he : (∫ t in Ioo (0:ℝ) 1, deriv profileAbelPhi (v*t)/sqrt (v-v*t)) =
      (1/sqrt v)*spatialAbelRescaledConvolution v := by
    rw [spatialAbelRescaledConvolution,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change deriv profileAbelPhi (v*t)/sqrt (v-v*t)=
      (1/sqrt v)*(spatialAbelContinuousSlope (v*t)/sqrt (1-t))
    rw [← spatialAbelContinuousSlope_eq_deriv (spatialAbel_scaled_mem hv ht),
      show v-v*t=v*(1-t) by ring,sqrt_mul hv.1.le]
    field_simp [hs.ne',(sqrt_pos.2 (sub_pos.mpr ht.2)).ne']
  rw [← h,he,← mul_assoc]
  have hv' : v*(1/sqrt v)=sqrt v := by
    field_simp [hs.ne']
    rw [sq_sqrt hv.1.le]
  rw [hv']

theorem spatialAbel_rescaled_integrand_continuousOn {v : ℝ} (hv : v∈Ioc (0:ℝ) 1) :
    ContinuousOn (fun t => spatialAbelContinuousSlope (v*t)/sqrt (1-t)) (Ioo (0:ℝ) 1) := by
  have hC : Continuous (fun t : ℝ => v*t) := continuous_const.mul continuous_id
  have hS : Continuous (fun t : ℝ => sqrt (1-t)) := continuous_sqrt.comp (continuous_const.sub continuous_id)
  exact (spatialAbelContinuousSlope_continuousOn.comp hC.continuousOn
    fun _ ht => Ioo_subset_Ioc_self (spatialAbel_scaled_mem hv ht)).div hS.continuousOn fun _ ht =>
      (sqrt_pos.2 (sub_pos.mpr ht.2)).ne'

private theorem spatialAbel_rescaled_integrand_bound {B : ℝ}
    (hB : ∀ x∈Ioc (0:ℝ) 1, ‖spatialAbelContinuousSlope x‖≤B*x^(-(3/4):ℝ))
    {v t : ℝ} (hv : v∈Ioc (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    ‖spatialAbelContinuousSlope (v*t)/sqrt (1-t)‖≤(B*v^(-(3/4):ℝ))*(t^(-(3/4):ℝ)/sqrt (1-t)) := by
  rw [norm_div,Real.norm_of_nonneg (sqrt_nonneg _)]
  have h := hB _ (Ioo_subset_Ioc_self (spatialAbel_scaled_mem hv ht))
  rw [mul_rpow hv.1.le ht.1.le] at h
  calc
    _ ≤ (B*(v^(-(3/4):ℝ)*t^(-(3/4):ℝ)))/sqrt (1-t) :=
      div_le_div_of_nonneg_right h (sqrt_nonneg _)
    _ = _ := by ring

/-- The rescaled Abel convolution is continuous up to the upper endpoint. -/
theorem spatialAbelRescaledConvolution_continuousOn :
    ContinuousOn spatialAbelRescaledConvolution (Ioc (0:ℝ) 1) := by
  intro s hs
  obtain ⟨B,hB,hbound⟩ := spatialAbelContinuousSlope_power_bound
  let a := s/2
  have ha : 0<a := div_pos hs.1 (by norm_num)
  have hsmall : a<s := by dsimp only [a]; linarith [hs.1]
  let K (t : ℝ) := t^(-(3/4):ℝ)/sqrt (1-t)
  have hI : IntegrableOn K (Ioo (0:ℝ) 1) volume := spatialAbel_beta_envelope_integrable
  change Tendsto (fun v => ∫ t in Ioo (0:ℝ) 1, spatialAbelContinuousSlope (v*t)/sqrt (1-t))
    (𝓝[Ioc (0:ℝ) 1] s) (𝓝 (spatialAbelRescaledConvolution s))
  apply tendsto_integral_filter_of_dominated_convergence (fun t => (B*a^(-(3/4):ℝ))*K t)
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact (spatialAbel_rescaled_integrand_continuousOn hv).aestronglyMeasurable measurableSet_Ioo
  · have hLow : ∀ᶠ v in 𝓝[Ioc (0:ℝ) 1] s, a<v :=
      (show ∀ᶠ v in 𝓝 s, a<v from Ioi_mem_nhds hsmall).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hLow] with v hv hav
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hK : 0≤K t := div_nonneg (rpow_nonneg ht.1.le _) (sqrt_nonneg _)
    exact (spatialAbel_rescaled_integrand_bound hbound hv ht).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ha hav.le (by norm_num)) hB) hK)
  · exact hI.const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hT : Continuous (fun v : ℝ => v*t) := continuous_id.mul_const t
    have hMul : ContinuousWithinAt (fun v : ℝ => v*t) (Ioc (0:ℝ) 1) s := hT.continuousAt.continuousWithinAt
    have hMaps : MapsTo (fun v : ℝ => v*t) (Ioc (0:ℝ) 1) (Ioc 0 1) :=
      fun _ hv => Ioo_subset_Ioc_self (spatialAbel_scaled_mem hv ht)
    have hc : ContinuousWithinAt (fun v => spatialAbelContinuousSlope (v*t)) (Ioc (0:ℝ) 1) s :=
      (spatialAbelContinuousSlope_continuousOn (s*t) (hMaps hs)).comp_of_eq hMul hMaps rfl
    exact (hc.div continuousWithinAt_const (sqrt_pos.2 (sub_pos.mpr ht.2)).ne').tendsto

/-- A power bound for the rescaled convolution, uniform on the positive Abel interval. -/
theorem spatialAbelRescaledConvolution_power_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ v∈Ioc (0:ℝ) 1, ‖spatialAbelRescaledConvolution v‖≤C*v^(-(3/4):ℝ) := by
  obtain ⟨B,hB,hbound⟩ := spatialAbelContinuousSlope_power_bound
  let K (t : ℝ) := t^(-(3/4):ℝ)/sqrt (1-t)
  have hK : IntegrableOn K (Ioo (0:ℝ) 1) volume := spatialAbel_beta_envelope_integrable
  have h0 : 0≤∫ t in Ioo (0:ℝ) 1, K t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact div_nonneg (rpow_nonneg ht.1.le _) (sqrt_nonneg _)
  refine ⟨B*(∫ t in Ioo (0:ℝ) 1, K t),mul_nonneg hB h0,?_⟩
  intro v hv
  let f (t : ℝ) := spatialAbelContinuousSlope (v*t)/sqrt (1-t)
  have hF : IntegrableOn f (Ioo (0:ℝ) 1) volume := by
    refine (hK.const_mul (B*v^(-(3/4):ℝ))).mono'
      ((spatialAbel_rescaled_integrand_continuousOn hv).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact spatialAbel_rescaled_integrand_bound hbound hv ht
  change ‖∫ t in Ioo (0:ℝ) 1, f t‖≤_
  calc
    _ ≤ ∫ t in Ioo (0:ℝ) 1, ‖f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioo (0:ℝ) 1, (B*v^(-(3/4):ℝ))*K t := by
      refine integral_mono_ae hF.norm (hK.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact spatialAbel_rescaled_integrand_bound hbound hv ht
    _ = _ := by rw [integral_const_mul]; ring

end
end PersymmetricExtremals.Chains.SineContinuum
