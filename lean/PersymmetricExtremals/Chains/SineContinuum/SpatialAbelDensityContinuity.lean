import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelRescaledConvolution

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section

private theorem spatialAbelSlopeConvolution_continuousOn :
    ContinuousOn profileAbelSlopeConvolution (Ioc (0:ℝ) 1) :=
  (continuous_sqrt.continuousOn.mul spatialAbelRescaledConvolution_continuousOn).congr
    fun _ hv => spatialAbelSlopeConvolution_rescale hv

private theorem spatialAbelPrimitive_hasDerivWithinAt {v : ℝ} (hv : v∈Ioc (0:ℝ) 1) :
    HasDerivWithinAt profileAbelPrimitive (profileAbelSlopeConvolution v) (Icc 0 1) v := by
  have hSm : AEStronglyMeasurable profileAbelSlopeConvolution (volume.restrict (Ioc (0:ℝ) 1)) :=
    spatialAbelSlopeConvolution_continuousOn.aestronglyMeasurable measurableSet_Ioc
  have hI : IntervalIntegrable profileAbelSlopeConvolution volume 0 v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1.le).2
      (profileAbelSlopeConvolution_integrable.1.mono_set (Ioc_subset_Ioc_right hv.2))
  have hE (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      profileAbelPrimitive s=∫ p in (0:ℝ)..s, profileAbelSlopeConvolution p :=
    profileAbelPrimitive_eq_integral_convolution hs
  rcases hv.2.eq_or_lt with rfl|h
  · have hN : Ioc (0:ℝ) 1∈𝓝[≤] (1:ℝ) := by
      filter_upwards [self_mem_nhdsWithin,(show ∀ᶠ s in 𝓝 (1:ℝ), 0<s from Ioi_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
        with s hs h0
      exact ⟨h0,hs⟩
    have hC := (spatialAbelSlopeConvolution_continuousOn 1 hv).mono_of_mem_nhdsWithin hN
    have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Iic (1:ℝ)) (t := Iic 1) hI
      ⟨Ioc (0:ℝ) 1,hN,hSm⟩ hC
    exact (hd.mono Icc_subset_Iic_self).congr hE (hE 1 (Ioc_subset_Icc_self hv))
  · have hN : Ioc (0:ℝ) 1∈𝓝 v := mem_of_superset (isOpen_Ioo.mem_nhds ⟨hv.1,h⟩) Ioo_subset_Ioc_self
    have hC := (spatialAbelSlopeConvolution_continuousOn v hv).continuousAt hN
    have hd := intervalIntegral.integral_hasDerivAt_right hI ⟨Ioc (0:ℝ) 1,hN,hSm⟩ hC
    exact hd.hasDerivWithinAt.congr hE (hE v (Ioc_subset_Icc_self hv))

/-- Pointwise identification of the stated Abel density with its rescaled convolution. -/
theorem spatialAbelDensity_rescale {v : ℝ} (hv : v∈Ioc (0:ℝ) 1) :
    profileAbelDensity v=v*spatialAbelRescaledConvolution v := by
  have hD := (spatialAbelPrimitive_hasDerivWithinAt hv).derivWithin
    (uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num) v (Ioc_subset_Icc_self hv))
  rw [profileAbelDensity,hD,spatialAbelSlopeConvolution_rescale hv,← mul_assoc,← pow_two,sq_sqrt hv.1.le]

/-- A uniform positive-power bound at the left endpoint of the Abel interval. -/
theorem spatialAbelDensity_power_bound :
    ∃ B : ℝ, 0≤B ∧ ∀ v∈Ioc (0:ℝ) 1, ‖profileAbelDensity v‖≤B*v^(1/4:ℝ) := by
  obtain ⟨B,hB,hE⟩ := spatialAbelRescaledConvolution_power_bound
  refine ⟨B,hB,?_⟩
  intro v hv
  rw [spatialAbelDensity_rescale hv,norm_mul,Real.norm_of_nonneg hv.1.le]
  calc
    _ ≤ v*(B*v^(-(3/4):ℝ)) := mul_le_mul_of_nonneg_left (hE v hv) hv.1.le
    _ = B*(v^((1:ℝ))*v^(-(3/4):ℝ)) := by rw [rpow_one]; ring
    _ = _ := by rw [← rpow_add hv.1,show (1:ℝ)+ -(3/4)=1/4 by norm_num]

/-- The article density is continuous on the closed Abel interval. -/
theorem spatialAbelDensity_continuousOn : ContinuousOn profileAbelDensity (Icc (0:ℝ) 1) := by
  have hC : ContinuousOn profileAbelDensity (Ioc (0:ℝ) 1) :=
    (continuous_id.continuousOn.mul spatialAbelRescaledConvolution_continuousOn).congr fun _ hv => spatialAbelDensity_rescale hv
  have hT : Tendsto profileAbelDensity (𝓝[>] (0:ℝ)) (𝓝 0) := by
    obtain ⟨B,hB,hE⟩ := spatialAbelDensity_power_bound
    have hbound : ∀ᶠ v in 𝓝[>] (0:ℝ), ‖profileAbelDensity v‖≤B*v^(1/4:ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with v hv
      exact hE v (Ioo_subset_Ioc_self hv)
    apply squeeze_zero_norm' hbound
    have h := ((continuous_rpow_const (q := (1/4:ℝ)) (by norm_num)).const_mul B).continuousAt
      (x := (0:ℝ))
    simpa only [zero_rpow (by norm_num : (1/4:ℝ)≠0),mul_zero] using (h.continuousWithinAt (s := Ioi 0)).tendsto
  intro v hv
  rcases hv.1.eq_or_lt with h|h
  · subst v
    rw [← Ioc_insert_left zero_le_one,continuousWithinAt_insert_self]
    have h0 : profileAbelDensity 0=0 := by simp [profileAbelDensity]
    change Tendsto profileAbelDensity (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 (profileAbelDensity 0))
    rw [h0]
    exact hT.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)
  · have hv' : v∈Ioc (0:ℝ) 1 := ⟨h,hv.2⟩
    apply (hC v hv').mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,(show ∀ᶠ s in 𝓝 v, 0<s from Ioi_mem_nhds h).filter_mono nhdsWithin_le_nhds] with s hs hs0
    exact ⟨hs0,hs.2⟩

end
end PersymmetricExtremals.Chains.SineContinuum
