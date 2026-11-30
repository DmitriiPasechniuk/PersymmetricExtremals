import PersymmetricExtremals.Chains.SineContinuum.PeriodAbelDensityIntegrability
import PersymmetricExtremals.Chains.SineContinuum.PeriodAbelSubstitution
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The Abel adjoint and the monomial moments in §6.6. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Filter MeasureTheory Real Set
open scoped Interval

theorem measurable_profileAbelPhi : Measurable profileAbelPhi := by
  have hF : Measurable hypergeometricF := by
    change Measurable (fun p => hypergeometricF p)
    simp_rw [hypergeometricF_regular_series]
    exact Measurable.tsum fun k => by fun_prop
  have hp : Measurable profileAbelParameter := by unfold profileAbelParameter; fun_prop
  have hq : Measurable (fun v => 1-profileAbelParameter v) := measurable_const.sub hp
  unfold profileAbelPhi
  exact (continuous_sqrt.measurable.mul ((hF.comp hp).pow_const 2)).mul ((hF.comp hq).pow_const 2)

private theorem profileAbelPhi_div_sqrt_integrable :
    IntegrableOn (fun v => profileAbelPhi v/sqrt v) (Ioo 0 1) := by
  have hi : IntervalIntegrable (fun v : ℝ => v^(-(1/4:ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (hi.const_mul (36*81))).mono'
    (measurable_profileAbelPhi.div continuous_sqrt.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with v hv
  have h0 := (profileAbelPhi_log_bound hv).1
  change ‖profileAbelPhi v/sqrt v‖ ≤ _
  rw [Real.norm_of_nonneg (div_nonneg h0 (sqrt_nonneg _))]
  calc
    _ ≤ ((36*81)*v^(1/4:ℝ))/sqrt v :=
      div_le_div_of_nonneg_right (profileAbelPhi_power_bound hv) (sqrt_nonneg _)
    _ = _ := by
      rw [sqrt_eq_rpow, mul_div_assoc, ← rpow_sub hv.1]
      norm_num

private theorem periodAbel_weight_kernel_integrable (i : ℕ) :
    Integrable (fun p : ℝ × ℝ =>
      profileAbelPhi p.1*p.2^((i:ℝ)-1/2)*periodAbelKernel (p.2-p.1))
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1))) := by
  let u := Ioo (0:ℝ) 1
  let μ : Measure ℝ := volume.restrict u
  have hP : Measurable (fun v => profileAbelPhi v/sqrt v) := measurable_profileAbelPhi.div continuous_sqrt.measurable
  have hi := periodAbel_kernel_product_integrable zero_le_one hP profileAbelPhi_div_sqrt_integrable
  have hm : Measurable (fun p : ℝ × ℝ => profileAbelPhi p.1*p.2^((i:ℝ)-1/2)*
      periodAbelKernel (p.2-p.1)) := by
    exact ((measurable_profileAbelPhi.comp measurable_fst).mul (by fun_prop)).mul
      (measurable_periodAbelKernel.comp (measurable_snd.sub measurable_fst))
  apply hi.mono hm.aestronglyMeasurable
  have hv : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ u :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hs : ∀ᵐ p ∂(μ.prod μ), p.2 ∈ u :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hv,hs] with p hp hq
  by_cases h : p.1 < p.2
  · have hk := periodAbelKernel_nonneg (p.2-p.1)
    have hPhi := (profileAbelPhi_log_bound hp).1
    have hrp := rpow_nonneg hq.1.le ((i:ℝ)-1/2)
    have hpS := sqrt_pos_of_pos hp.1
    have hqS := sqrt_pos_of_pos hq.1
    have hratio : p.2^((i:ℝ)-1/2) ≤ (sqrt p.1)⁻¹ := by
      rw [rpow_sub hq.1, rpow_natCast, ← sqrt_eq_rpow, ← one_div]
      apply (div_le_div_of_nonneg_right (pow_le_one₀ hq.1.le hq.2.le) hqS.le).trans
      exact div_le_div_of_nonneg_left (by norm_num) hpS (sqrt_le_sqrt h.le)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hPhi hrp) hk),
      Real.norm_of_nonneg (mul_nonneg (div_nonneg hPhi hpS.le) hk), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hPhi) hk
  · have hz : periodAbelKernel (p.2-p.1) = 0 := by
      unfold periodAbelKernel
      exact ite_eq_right (fun hh => h (sub_pos.mp hh))
    simp [hz]

private theorem periodAbel_weighted_upper_slice (i : ℕ) {v : ℝ} (hv : v ∈ Ioo 0 1) :
    (∫ s in Ioo (0:ℝ) 1, profileAbelPhi v*s^((i:ℝ)-1/2)*periodAbelKernel (s-v)) =
      profileAbelPhi v*(∫ s in Ioo v 1, s^((i:ℝ)-1/2)/sqrt (s-v)) := by
  have he (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      profileAbelPhi v*s^((i:ℝ)-1/2)*periodAbelKernel (s-v) =
      (Ioo v 1).indicator (fun t => profileAbelPhi v*(t^((i:ℝ)-1/2)/sqrt (t-v))) s := by
    unfold periodAbelKernel
    by_cases h : v < s
    · rw [ite_eq_left (sub_pos.mpr h), indicator_of_mem (show s ∈ Ioo v 1 from ⟨h,hs.2⟩)]
      ring
    · rw [ite_eq_right (fun hh => h (sub_pos.mp hh)), mul_zero, indicator_of_notMem (fun hh => h hh.1)]
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hv.1.le), integral_const_mul]

theorem periodAbel_adjoint_fubini (i : ℕ) :
    IntegrableOn (fun v => profileAbelPhi v*(∫ s in Ioo v 1, s^((i:ℝ)-1/2)/sqrt (s-v)))
      (Ioo 0 1) ∧
    (∫ s in Ioo (0:ℝ) 1, s^((i:ℝ)-1/2)*profileAbelPrimitive s) =
      ∫ v in Ioo (0:ℝ) 1, profileAbelPhi v*(∫ s in Ioo v 1, s^((i:ℝ)-1/2)/sqrt (s-v)) := by
  have hi := periodAbel_weight_kernel_integrable i
  have hSwap := integral_integral_swap
    (f := fun v s => profileAbelPhi v*s^((i:ℝ)-1/2)*periodAbelKernel (s-v)) hi
  constructor
  · apply hi.integral_prod_left.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with v hv
    exact periodAbel_weighted_upper_slice i hv
  · calc
      _ = ∫ s in Ioo (0:ℝ) 1, ∫ v in Ioo (0:ℝ) 1,
          profileAbelPhi v*s^((i:ℝ)-1/2)*periodAbelKernel (s-v) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        change s^((i:ℝ)-1/2)*profileAbelPrimitive s =
          ∫ v in Ioo (0:ℝ) 1, profileAbelPhi v*s^((i:ℝ)-1/2)*periodAbelKernel (s-v)
        simp_rw [show ∀ v : ℝ, profileAbelPhi v*s^((i:ℝ)-1/2)*periodAbelKernel (s-v) =
          s^((i:ℝ)-1/2)*(profileAbelPhi v*periodAbelKernel (s-v)) from fun v => by ring]
        rw [integral_const_mul, periodAbel_kernel_lower_slice ⟨hs.1,hs.2.le⟩]
        rfl
      _ = ∫ v in Ioo (0:ℝ) 1, ∫ s in Ioo (0:ℝ) 1,
          profileAbelPhi v*s^((i:ℝ)-1/2)*periodAbelKernel (s-v) := hSwap.symm
      _ = _ := setIntegral_congr_fun measurableSet_Ioo fun v hv => periodAbel_weighted_upper_slice i hv

private theorem periodWeight_deriv (i : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t^((i:ℝ)+1/2)) (((i:ℝ)+1/2)*s^((i:ℝ)-1/2)) s := by
  have h := (hasDerivAt_id s).rpow_const (p := (i:ℝ)+1/2) (Or.inl hs.ne')
  refine (show HasDerivAt (fun t : ℝ => t^((i:ℝ)+1/2)) _ s from h).congr_deriv ?_
  change 1*((i:ℝ)+1/2)*s^((i:ℝ)+1/2-1) = _
  rw [one_mul, show (i:ℝ)+1/2-1=(i:ℝ)-1/2 by ring]

private theorem periodWeight_absolutelyContinuous (i : ℕ) :
    AbsolutelyContinuousOnInterval (fun s : ℝ => s^((i:ℝ)+1/2)) 0 1 := by
  let a : ℝ := (i:ℝ)+1/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hC := Real.continuous_rpow_const ha.le
  have hi : IntervalIntegrable (fun s : ℝ => a*s^(a-1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a-1)).const_mul a
  apply (hi.absolutelyContinuousOnInterval_intervalIntegral (by simp : (0:ℝ) ∈ uIcc 0 1)).congr
  rw [uIcc_of_le zero_le_one]
  intro s hs
  change (∫ t in (0:ℝ)..s, a*t^(a-1)) = s^a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hC.continuousOn
      (f := fun t : ℝ => t^a)
      (fun t ht => by
        simpa only [a, show (i:ℝ)+1/2-1=(i:ℝ)-1/2 by ring] using periodWeight_deriv i ht.1)
      (hi.mono_set (by
        rw [uIcc_of_le hs.1,uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right hs.2)),
    zero_rpow ha.ne', sub_zero]

theorem profileAbelDensity_adjoint_moment (i : ℕ) :
    (∫ s in (0:ℝ)..1, s^i*profileAbelDensity s) =
      ∫ v in Ioo (0:ℝ) 1, profileAbelPhi v *
        (1/sqrt (1-v)-((i:ℝ)+1/2)*(∫ s in Ioo v 1, s^((i:ℝ)-1/2)/sqrt (s-v))) := by
  let a : ℝ := (i:ℝ)+1/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hParts := (periodWeight_absolutelyContinuous i).integral_mul_deriv_eq_deriv_mul
    profileAbelPrimitive_absolutelyContinuous
  have hOne : (∫ s in Ioo (0:ℝ) 1, profileAbelPhi s*(1/sqrt (1-s))) =
      profileAbelPrimitive 1 := by
    rw [profileAbelPrimitive,intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    simp_rw [mul_one_div]
  have hLeft : (∫ s in (0:ℝ)..1, s^i*profileAbelDensity s) =
      ∫ s in (0:ℝ)..1, s^a * deriv profileAbelPrimitive s := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le zero_le_one]
    intro s hs
    change s^i*profileAbelDensity s = s^((i:ℝ)+1/2) * deriv profileAbelPrimitive s
    rw [profileAbelDensity_interior hs, rpow_add hs.1,
      rpow_natCast, ← sqrt_eq_rpow, mul_assoc]
  have hRight : (∫ s in (0:ℝ)..1, deriv (fun t : ℝ => t^a) s * profileAbelPrimitive s) =
      a*(∫ s in Ioo (0:ℝ) 1, s^((i:ℝ)-1/2)*profileAbelPrimitive s) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    change deriv (fun t : ℝ => t^a) s * profileAbelPrimitive s =
      a*(s^((i:ℝ)-1/2)*profileAbelPrimitive s)
    rw [(periodWeight_deriv i hs.1).deriv, ← mul_assoc]
  change (∫ s in (0:ℝ)..1, s^a * deriv profileAbelPrimitive s) =
    1^a * profileAbelPrimitive 1 - 0^a * profileAbelPrimitive 0 -
      ∫ s in (0:ℝ)..1, deriv (fun t : ℝ => t^a) s * profileAbelPrimitive s at hParts
  rw [hLeft,hParts,hRight,one_rpow, one_mul,zero_rpow ha.ne',zero_mul,sub_zero,
    (periodAbel_adjoint_fubini i).2, ← hOne, ← integral_const_mul]
  have hFirst : IntegrableOn (fun v => profileAbelPhi v*(1/sqrt (1-v))) (Ioo 0 1) := by
    simp_rw [one_div]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((intervalIntegrable_inv_sqrt_sub zero_le_one).continuousOn_mul (by
        rw [uIcc_of_le zero_le_one]
        exact profileAbelPhi_continuousOn))
  rw [← integral_sub hFirst ((periodAbel_adjoint_fubini i).1.const_mul a)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v _
  change profileAbelPhi v*(1/sqrt (1-v)) -
      a*(profileAbelPhi v*(∫ s in Ioo v 1, s^((i:ℝ)-1/2)/sqrt (s-v))) = _
  dsimp only [a]
  ring

theorem profileXi_period_monomials (n : ℕ) :
    π*profileXi n = π^2*profileFrequency n^2 *
      ∑ i ∈ Finset.range (n+1), periodCoefficient n i *
        ∫ v in (0:ℝ)..1, v^i*profileAbelDensity v :=
  profileXi_period_monomials_of_integrable profileAbelDensity_integrable n

end

end PersymmetricExtremals.Chains.SineContinuum
