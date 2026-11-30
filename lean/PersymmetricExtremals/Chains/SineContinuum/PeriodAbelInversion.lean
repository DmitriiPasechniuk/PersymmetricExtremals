import PersymmetricExtremals.Chains.SineContinuum.PeriodAbelDensityIntegrability
import PersymmetricExtremals.Chains.SineContinuum.PeriodAbelSubstitution

/-! Repeated Abel integration and inversion on the profile. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Filter MeasureTheory Real Set
open scoped Interval Topology

theorem profileAbel_arcsine_normalization {v : ℝ} (hv : v ∈ Ioc 0 1) :
    IntegrableOn (fun s => (sqrt (s*(v-s)))⁻¹) (Ioo 0 v) ∧
      (∫ s in Ioo 0 v, (sqrt (s*(v-s)))⁻¹) = π := by
  let θ := arcsin (sqrt v)
  have hS : 0 < sqrt v := sqrt_pos_of_pos hv.1
  have hS1 : sqrt v ≤ 1 := by simpa only [sqrt_one] using sqrt_le_sqrt hv.2
  have hθ : θ ∈ Ioo 0 π :=
    ⟨arcsin_pos.mpr hS,(arcsin_le_pi_div_two _).trans_lt (by linarith [pi_pos])⟩
  have hSin : sin θ^2 = v := by
    unfold θ
    rw [sin_arcsin (by linarith) hS1,sq_sqrt hv.1.le]
  have hOne (x : ℝ) : legendre 0 x = 1 := by
    have h := periodCoefficient_expansion 0 ((1-x)/2)
    rw [show 1-2*((1-x)/2)=x by ring] at h
    simpa [periodCoefficient] using h
  have h := profileAbel_legendre (n:=0) hθ
  simp only [hOne,hSin,one_pow,profileAbelTransform,one_div] at h
  refine ⟨h.1,?_⟩
  have he := congrArg (fun x : ℝ => π*x) h.2
  change π * (π⁻¹ * (∫ s in Ioo 0 v, (sqrt (s*(v-s)))⁻¹)) = π*1 at he
  rwa [← mul_assoc,mul_inv_cancel₀ pi_ne_zero,one_mul,mul_one] at he

private theorem periodAbel_double_upper_slice {v t : ℝ} (hv : v ∈ Ioc 0 1) (ht : t ∈ Ioo 0 v) :
    IntegrableOn (fun s => periodAbelKernel (s-t)*periodAbelKernel (v-s)) (Ioo 0 v) ∧
      (∫ s in Ioo 0 v, periodAbelKernel (s-t)*periodAbelKernel (v-s)) = π := by
  let F (x : ℝ) := (sqrt (x*((v-t)-x)))⁻¹
  have hvT : v-t ∈ Ioc 0 1 := ⟨sub_pos.mpr ht.2,(sub_le_self _ ht.1.le).trans hv.2⟩
  obtain ⟨hF,hI⟩ := profileAbel_arcsine_normalization hvT
  have hShift : IntegrableOn (fun s => F (s-t)) (Ioo t v) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2.le]
    have h := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hvT.1.le).2 hF).comp_sub_right t
    simpa only [zero_add,sub_add_cancel] using h
  have he (s : ℝ) (hs : s ∈ Ioo 0 v) :
      periodAbelKernel (s-t)*periodAbelKernel (v-s) =
        (Ioo t v).indicator (fun u => F (u-t)) s := by
    unfold periodAbelKernel
    rw [ite_eq_left (sub_pos.mpr hs.2)]
    by_cases h : t < s
    · rw [ite_eq_left (sub_pos.mpr h), indicator_of_mem (show s ∈ Ioo t v from ⟨h,hs.2⟩)]
      dsimp only [F]
      rw [show v-t-(s-t)=v-s by ring,sqrt_mul (sub_nonneg.mpr h.le), one_div, one_div, mul_inv]
    · rw [ite_eq_right (fun h' => h (sub_pos.mp h')),zero_mul,
        indicator_of_notMem (fun hh => h hh.1)]
  have hSub : Ioo t v ⊆ Ioo 0 v := Ioo_subset_Ioo_left ht.1.le
  constructor
  · apply (integrableOn_congr_fun he measurableSet_Ioo).2
    rw [IntegrableOn,integrable_indicator_iff measurableSet_Ioo]
    change Integrable _ ((volume.restrict (Ioo 0 v)).restrict (Ioo t v))
    rw [Measure.restrict_restrict_of_subset hSub]
    exact hShift
  · rw [setIntegral_congr_fun measurableSet_Ioo he,integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hSub,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.2.le,intervalIntegral.integral_comp_sub_right F t,
      sub_self,intervalIntegral.integral_of_le hvT.1.le,integral_Ioc_eq_integral_Ioo]
    exact hI

theorem periodAbel_double_kernel_integrable {v : ℝ} (hv : v ∈ Ioc 0 1) {a : ℝ → ℝ}
    (ha : Measurable a) (hi : IntegrableOn a (Ioo 0 v)) :
    Integrable (fun p : ℝ × ℝ => a p.1*(periodAbelKernel (p.2-p.1)*periodAbelKernel (v-p.2)))
      ((volume.restrict (Ioo 0 v)).prod (volume.restrict (Ioo 0 v))) := by
  have hm : Measurable (fun p : ℝ × ℝ => a p.1*
      (periodAbelKernel (p.2-p.1)*periodAbelKernel (v-p.2))) :=
    (ha.comp measurable_fst).mul
      ((measurable_periodAbelKernel.comp (measurable_snd.sub measurable_fst)).mul
        (measurable_periodAbelKernel.comp (measurable_const.sub measurable_snd)))
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=v))] with t ht
    exact (periodAbel_double_upper_slice hv ht).1.const_mul _
  · apply (hi.norm.mul_const π).congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=v))] with t ht
    change ‖a t‖*π = ∫ s in Ioo 0 v, ‖a t*(periodAbelKernel (s-t)*periodAbelKernel (v-s))‖
    simp only [norm_mul,Real.norm_of_nonneg (periodAbelKernel_nonneg _)]
    rw [integral_const_mul, (periodAbel_double_upper_slice hv ht).2]

theorem periodAbel_repeated_integral {v : ℝ} (hv : v ∈ Ioc 0 1) {a : ℝ → ℝ}
    (ha : Measurable a) (hi : IntegrableOn a (Ioo 0 v)) :
    (∫ s in Ioo 0 v, (∫ t in (0:ℝ)..s, a t/sqrt (s-t))/sqrt (v-s)) =
      π*(∫ t in (0:ℝ)..v, a t) := by
  have h := integral_integral_swap
    (f := fun t s => a t*(periodAbelKernel (s-t)*periodAbelKernel (v-s)))
      (periodAbel_double_kernel_integrable hv ha hi)
  calc
    _ = ∫ s in Ioo 0 v, ∫ t in Ioo 0 v, a t*(periodAbelKernel (s-t)*periodAbelKernel (v-s)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      change (∫ t in (0:ℝ)..s, a t/sqrt (s-t))/sqrt (v-s) =
        ∫ t in Ioo 0 v, a t*(periodAbelKernel (s-t)*periodAbelKernel (v-s))
      simp_rw [show ∀ t : ℝ, a t*(periodAbelKernel (s-t)*periodAbelKernel (v-s)) =
        (a t*periodAbelKernel (s-t))*periodAbelKernel (v-s) from fun _ => by ring]
      rw [integral_mul_const,periodAbel_kernel_lower_slice ⟨hs.1,hs.2.le⟩,
        periodAbelKernel,ite_eq_left (sub_pos.mpr hs.2),mul_one_div]
    _ = ∫ t in Ioo 0 v, ∫ s in Ioo 0 v, a t*(periodAbelKernel (s-t)*periodAbelKernel (v-s)) := h.symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le hv.1.le,integral_Ioc_eq_integral_Ioo,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      change (∫ s in Ioo 0 v, a t*(periodAbelKernel (s-t)*periodAbelKernel (v-s))) = π*a t
      rw [integral_const_mul,(periodAbel_double_upper_slice hv ht).2,mul_comm]

theorem profileAbelTransform_density {v : ℝ} (hv : v ∈ Icc 0 1) :
    profileAbelTransform profileAbelDensity v = profileAbelPhi v := by
  rcases hv.1.eq_or_lt with h0 | hp
  · rw [← h0,profileAbelPhi_at_zero,profileAbelTransform,Ioo_self,setIntegral_empty,mul_zero]
  have hv' : v ∈ Ioc 0 1 := ⟨hp,hv.2⟩
  have hAE := profileAbelDensity_eq_convolution_ae.filter_mono
    (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hv.2) le_rfl))
  have he : (∫ s in Ioo 0 v, profileAbelDensity s/sqrt (s*(v-s))) =
      ∫ s in Ioo 0 v, profileAbelSlopeConvolution s/sqrt (v-s) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=v)),hAE] with s hs he
    rw [he,sqrt_mul hs.1.le]
    field_simp [(sqrt_pos_of_pos hs.1).ne',(sqrt_pos_of_pos (sub_pos.mpr hs.2)).ne']
  have hint : IntegrableOn (deriv profileAbelPhi) (Ioo 0 v) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      profileAbelPhi_derivative_integrable).mono_set (Ioo_subset_Ioo_right hv.2)
  rw [profileAbelTransform,he]
  change (1/π)*(∫ s in Ioo 0 v, (∫ t in (0:ℝ)..s, deriv profileAbelPhi t/sqrt (s-t))/sqrt (v-s)) = _
  rw [periodAbel_repeated_integral hv' (measurable_deriv profileAbelPhi) hint,
    ← profileAbelPhi_eq_integral_derivative hv]
  field_simp [pi_ne_zero]

theorem periodAbel_transform_eq_zero_injective {a : ℝ → ℝ}
    (ha : Measurable a) (hi : IntervalIntegrable a volume 0 1)
    (h0 : (fun s => ∫ t in (0:ℝ)..s, a t/sqrt (s-t)) =ᵐ[volume.restrict (Ioo 0 1)] 0) :
    a =ᵐ[volume.restrict (Ioo 0 1)] 0 := by
  have hPrimitive (v : ℝ) (hv : v ∈ Icc 0 1) : (∫ t in (0:ℝ)..v, a t) = 0 := by
    rcases hv.1.eq_or_lt with h | h
    · rw [← h,intervalIntegral.integral_same]
    have hv' : v ∈ Ioc 0 1 := ⟨h,hv.2⟩
    have hI : IntegrableOn a (Ioo 0 v) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hi).mono_set
        (Ioo_subset_Ioo_right hv.2)
    have hw := periodAbel_repeated_integral hv' ha hI
    have hNull : (∫ s in Ioo 0 v, (∫ t in (0:ℝ)..s, a t/sqrt (s-t))/sqrt (v-s)) = 0 := by
      have hAE := h0.filter_mono
        (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hv.2) le_rfl))
      calc
        _ = ∫ _ in Ioo (0:ℝ) v, (0:ℝ) := by
          apply integral_congr_ae
          filter_upwards [hAE] with s hA
          change (∫ t in (0:ℝ)..s, a t/sqrt (s-t)) = 0 at hA
          rw [hA,zero_div]
        _ = 0 := integral_zero _ _
    rw [hNull] at hw
    exact (mul_eq_zero.mp hw.symm).resolve_left pi_ne_zero
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1)),
    hi.ae_hasDerivAt_integral.filter_mono (ae_mono Measure.restrict_le_self)] with s hs hd
  have hs' : s ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hs
  have hD := hd hs' 0 (by simp)
  have hEq : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 s] (fun x => ∫ t in (0:ℝ)..x, a t) := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
    exact (hPrimitive u hu).symm
  have hConstant := (hD.congr_of_eventuallyEq hEq).deriv
  simpa using hConstant.symm

private theorem periodAbel_inner_intervalIntegrable_ae {a : ℝ → ℝ}
    (ha : Measurable a) (hi : IntervalIntegrable a volume 0 1) :
    ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 1),
      IntervalIntegrable (fun t => a t/sqrt (s-t)) volume 0 s := by
  have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hi
  have hProd := (periodAbel_kernel_product_integrable zero_le_one ha hI).prod_left_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1)),hProd] with s hs hslice
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le]
  have hs' : IntegrableOn (fun t => a t*periodAbelKernel (s-t)) (Ioo (0:ℝ) s) :=
    (show IntegrableOn (fun t => a t*periodAbelKernel (s-t)) (Ioo (0:ℝ) 1) volume from hslice).mono_set
      (Ioo_subset_Ioo_right hs.2.le)
  apply hs'.congr_fun _ measurableSet_Ioo
  intro t ht
  change a t*periodAbelKernel (s-t) = a t/sqrt (s-t)
  rw [periodAbelKernel,ite_eq_left (sub_pos.mpr ht.2),mul_one_div]

theorem periodAbel_transform_injective {a b : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (hA : IntervalIntegrable a volume 0 1) (hB : IntervalIntegrable b volume 0 1)
    (hE : (fun s => ∫ t in (0:ℝ)..s, a t/sqrt (s-t)) =ᵐ[volume.restrict (Ioo 0 1)]
      (fun s => ∫ t in (0:ℝ)..s, b t/sqrt (s-t))) :
    a =ᵐ[volume.restrict (Ioo 0 1)] b := by
  have h0 : (fun s => ∫ t in (0:ℝ)..s, (a-b) t/sqrt (s-t)) =ᵐ[volume.restrict (Ioo 0 1)] 0 := by
    filter_upwards [periodAbel_inner_intervalIntegrable_ae ha hA,
      periodAbel_inner_intervalIntegrable_ae hb hB,hE] with s hsA hsB hEq
    change (∫ t in (0:ℝ)..s, (a t-b t)/sqrt (s-t)) = 0
    simp_rw [sub_div,intervalIntegral.integral_sub hsA hsB]
    exact sub_eq_zero.mpr hEq
  filter_upwards [periodAbel_transform_eq_zero_injective (ha.sub hb) (hA.sub hB) h0] with s hs
  exact sub_eq_zero.mp hs

end

end PersymmetricExtremals.Chains.SineContinuum
