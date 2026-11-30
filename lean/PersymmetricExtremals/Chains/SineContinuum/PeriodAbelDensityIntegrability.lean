import PersymmetricExtremals.Chains.SineContinuum.PeriodAbelKernel
import PersymmetricExtremals.Chains.SineContinuum.PeriodAbelRegularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The Abel primitive is absolutely continuous and its density is integrable. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Filter MeasureTheory Real Set
open scoped Interval Topology

theorem intervalIntegrable_inv_sqrt_sub {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (fun x => (sqrt (s-x))⁻¹) volume 0 s := by
  have hi : IntervalIntegrable (fun x : ℝ => (sqrt x)⁻¹) volume 0 s := by
    apply (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=s)
      (r:=-(1/2:ℝ)) (by norm_num)).congr_uIoo
    rw [uIoo_of_le hs]
    intro x hx
    change x^(-(1/2:ℝ)) = (sqrt x)⁻¹
    rw [rpow_neg hx.1.le, sqrt_eq_rpow]
  simpa only [sub_zero, sub_self] using (hi.comp_sub_left s).symm

def profileAbelSlopeConvolution (s : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..s, deriv profileAbelPhi v/sqrt (s-v)

theorem profileAbelSlopeConvolution_integrable :
    IntervalIntegrable profileAbelSlopeConvolution volume 0 1 := by
  apply periodAbel_kernel_density_integrable zero_le_one (measurable_deriv profileAbelPhi)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 profileAbelPhi_derivative_integrable

private theorem profileAbelPrimitive_eq_smoothed_slope {s : ℝ} (hs : s ∈ Icc 0 1) :
    profileAbelPrimitive s = ∫ v in (0:ℝ)..s, (deriv profileAbelPhi v)*(2*sqrt (s-v)) := by
  let g (v : ℝ) := 2*sqrt (s-v)
  have hC : Continuous g := by unfold g; fun_prop
  have hsub : uIcc (0:ℝ) s ⊆ Icc 0 1 := by
    rw [uIcc_of_le hs.1]
    exact Icc_subset_Icc_right hs.2
  have hD : IntervalIntegrable (deriv profileAbelPhi) volume 0 s :=
    profileAbelPhi_derivative_integrable.mono_set (by rwa [uIcc_of_le zero_le_one])
  have hgD : IntervalIntegrable (fun v => -(sqrt (s-v))⁻¹) volume 0 s :=
    (intervalIntegrable_inv_sqrt_sub hs.1).neg
  have hg (v : ℝ) (hv : v ∈ Ioo 0 s) : HasDerivAt g (-(sqrt (s-v))⁻¹) v := by
    have h := ((hasDerivAt_const v s).sub (hasDerivAt_id v)).sqrt (sub_pos.mpr hv.2).ne'
    refine (show HasDerivAt g _ v from h.const_mul 2).congr_deriv ?_
    change 2*((0-1)/(2*sqrt (s-v))) = _
    field_simp [(sqrt_pos_of_pos (sub_pos.mpr hv.2)).ne']
    norm_num
  have hin := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (profileAbelPhi_continuousOn.mono hsub) hC.continuousOn
    (u:=profileAbelPhi) (v:=g) (u':=deriv profileAbelPhi)
    (v':=fun v => -(sqrt (s-v))⁻¹)
    (fun v hv => by
      have he : v ∈ Ioo (0:ℝ) s := by simpa [min_eq_left hs.1,max_eq_right hs.1] using hv
      exact (profileAbelPhi_hasDerivAt ⟨he.1,he.2.trans_le hs.2⟩).differentiableAt.hasDerivAt)
    (fun v hv => hg v (by simpa [min_eq_left hs.1,max_eq_right hs.1] using hv)) hD hgD
  simp only [g, sub_self, sqrt_zero, mul_zero, profileAbelPhi_at_zero, zero_mul, sub_zero,
    zero_sub, mul_neg, ← intervalIntegral.integral_neg] at hin
  unfold profileAbelPrimitive
  simpa only [div_eq_mul_inv, intervalIntegral.integral_neg, neg_inj] using hin

theorem profileAbelPrimitive_eq_integral_convolution {s : ℝ} (hs : s ∈ Icc 0 1) :
    profileAbelPrimitive s = ∫ v in (0:ℝ)..s, profileAbelSlopeConvolution v := by
  rw [profileAbelPrimitive_eq_smoothed_slope hs]
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    profileAbelPhi_derivative_integrable
  exact (periodAbel_kernel_integral_swap hs.1 (measurable_deriv profileAbelPhi)
    (h.mono_set (Ioo_subset_Ioo_right hs.2))).symm

theorem profileAbelPrimitive_absolutelyContinuous :
    AbsolutelyContinuousOnInterval profileAbelPrimitive 0 1 := by
  apply (profileAbelSlopeConvolution_integrable.absolutelyContinuousOnInterval_intervalIntegral (by simp : (0:ℝ) ∈ uIcc 0 1)).congr
  rw [uIcc_of_le zero_le_one]
  intro s hs
  exact (profileAbelPrimitive_eq_integral_convolution hs).symm

private theorem profileAbelPrimitive_deriv_ae :
    deriv profileAbelPrimitive =ᵐ[volume.restrict (Ioo 0 1)] profileAbelSlopeConvolution := by
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1)),
    profileAbelSlopeConvolution_integrable.ae_hasDerivAt_integral.filter_mono
      (ae_mono Measure.restrict_le_self)] with s hs hd
  have hs' : s ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hs
  have hg := hd hs' 0 (by simp)
  apply (hg.congr_of_eventuallyEq ?_).deriv
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
  exact profileAbelPrimitive_eq_integral_convolution ht

theorem profileAbelDensity_integrable :
    IntervalIntegrable profileAbelDensity volume 0 1 := by
  have hi := profileAbelPrimitive_absolutelyContinuous.intervalIntegrable_deriv.continuousOn_mul
    continuous_sqrt.continuousOn
  apply hi.congr_uIoo
  rw [uIoo_of_le zero_le_one]
  intro s hs
  exact (profileAbelDensity_interior hs).symm

theorem profileAbelDensity_eq_convolution_ae :
    profileAbelDensity =ᵐ[volume.restrict (Ioo 0 1)]
      (fun v => sqrt v * profileAbelSlopeConvolution v) := by
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1)),
    profileAbelPrimitive_deriv_ae] with v hv hD
  rw [profileAbelDensity_interior hv,hD]

end

end PersymmetricExtremals.Chains.SineContinuum
