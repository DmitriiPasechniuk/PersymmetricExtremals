import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrability and change of order for the triangular Abel kernel. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Real Set
open scoped Interval

def periodAbelKernel (x : ℝ) : ℝ := if 0 < x then 1/sqrt x else 0

theorem measurable_periodAbelKernel : Measurable periodAbelKernel := by
  change Measurable ((Ioi (0:ℝ)).indicator (fun x => 1/sqrt x))
  exact (by fun_prop : Measurable (fun x : ℝ => 1/sqrt x)).indicator measurableSet_Ioi

theorem periodAbelKernel_nonneg (x : ℝ) : 0 ≤ periodAbelKernel x := by
  unfold periodAbelKernel
  split <;> positivity

theorem periodAbelKernel_upper_slice {s v : ℝ} (hv : v ∈ Ioo 0 s) :
    IntegrableOn (fun x => periodAbelKernel (x-v)) (Ioo 0 s) ∧
      (∫ x in Ioo 0 s, periodAbelKernel (x-v)) = 2*sqrt (s-v) := by
  have hv₁ : v < s := hv.2
  let K (x : ℝ) : ℝ := 1/sqrt x
  have hrpow (x : ℝ) (hx : 0 < x) : K x = x^(-(1/2:ℝ)) := by
    change 1/sqrt x = _
    rw [rpow_neg hx.le, sqrt_eq_rpow, one_div]
  have hint : IntervalIntegrable K volume 0 (s-v) := by
    apply (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=s-v)
      (r:=-(1/2:ℝ)) (by norm_num)).congr_uIoo
    rw [uIoo_of_le (sub_nonneg.mpr hv₁.le)]
    intro x hx
    exact (hrpow x hx.1).symm
  have htran : IntervalIntegrable (fun x => K (x-v)) volume v s := by
    simpa only [zero_add, sub_add_cancel] using hint.comp_sub_right v
  have he (x : ℝ) (hx : x ∈ Ioo 0 s) :
      periodAbelKernel (x-v) = (Ioo v s).indicator (fun y => K (y-v)) x := by
    unfold periodAbelKernel
    by_cases hh : v < x
    · rw [ite_eq_left (sub_pos.mpr hh), indicator_of_mem (show x ∈ Ioo v s from ⟨hh,hx.2⟩)]
    · rw [ite_eq_right (fun hp => hh (sub_pos.mp hp)), indicator_of_notMem (fun xh => hh xh.1)]
  have hset : Ioo v s ⊆ Ioo 0 s := Ioo_subset_Ioo_left hv.1.le
  constructor
  · apply (integrableOn_congr_fun he measurableSet_Ioo).2
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    change Integrable _ ((volume.restrict (Ioo 0 s)).restrict (Ioo v s))
    rw [Measure.restrict_restrict_of_subset hset]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hv₁.le).1 htran
  · rw [setIntegral_congr_fun measurableSet_Ioo he, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hset, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hv₁.le, intervalIntegral.integral_comp_sub_right K v,
      sub_self]
    have hchange : (∫ x in (0:ℝ)..s-v, K x) = ∫ x in (0:ℝ)..s-v, x^(-(1/2:ℝ)) := by
      apply intervalIntegral.integral_congr_uIoo
      rw [uIoo_of_le (sub_nonneg.mpr hv₁.le)]
      intro x hx
      exact hrpow x hx.1
    rw [hchange, integral_rpow (r:=-(1/2:ℝ)) (Or.inl (by norm_num))]
    norm_num [sqrt_eq_rpow]
    ring

theorem periodAbel_kernel_product_integrable {s : ℝ} (hs : 0 ≤ s) {a : ℝ → ℝ}
    (ha : Measurable a) (hint : IntegrableOn a (Ioo 0 s)) :
    Integrable (fun p : ℝ × ℝ => a p.1*periodAbelKernel (p.2-p.1))
      ((volume.restrict (Ioo 0 s)).prod (volume.restrict (Ioo 0 s))) := by
  have hm : Measurable (fun p : ℝ × ℝ => a p.1*periodAbelKernel (p.2-p.1)) :=
    (ha.comp measurable_fst).mul (measurable_periodAbelKernel.comp (measurable_snd.sub measurable_fst))
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=s))] with v hv
    exact (periodAbelKernel_upper_slice hv).1.const_mul _
  · have ha' : IntervalIntegrable (fun v => |a v|) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs]
      simpa only [IntegrableOn, Real.norm_eq_abs] using hint.norm
    have hb : IntervalIntegrable (fun v => |a v| * (2*sqrt (s-v))) volume 0 s :=
      ha'.mul_continuousOn (by fun_prop)
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs).1 hb).congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=s))] with v hv
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (periodAbelKernel_nonneg _)]
    rw [integral_const_mul, (periodAbelKernel_upper_slice hv).2]

theorem periodAbel_kernel_lower_slice {s x : ℝ} (hx : x ∈ Ioc 0 s) (a : ℝ → ℝ) :
    (∫ v in Ioo 0 s, a v*periodAbelKernel (x-v)) =
      ∫ v in (0:ℝ)..x, a v/sqrt (x-v) := by
  have hp (v : ℝ) (hv : v ∈ Ioo 0 s) :
      a v*periodAbelKernel (x-v) =
        (Ioo 0 x).indicator (fun w => a w/sqrt (x-w)) v := by
    unfold periodAbelKernel
    by_cases h : v < x
    · rw [ite_eq_left (sub_pos.mpr h), indicator_of_mem (show v ∈ Ioo 0 x from ⟨hv.1,h⟩), mul_one_div]
    · rw [ite_eq_right (fun hh => h (sub_pos.mp hh)),
        indicator_of_notMem (fun hh => h hh.2), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hp, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hx.1.le]

theorem periodAbel_kernel_integral_swap {s : ℝ} (hs : 0 ≤ s) {a : ℝ → ℝ}
    (ha : Measurable a) (hi : IntegrableOn a (Ioo 0 s)) :
    (∫ x in (0:ℝ)..s, ∫ v in (0:ℝ)..x, a v/sqrt (x-v)) =
      ∫ v in (0:ℝ)..s, a v*(2*sqrt (s-v)) := by
  have h := integral_integral_swap
    (f := fun v x => a v*periodAbelKernel (x-v)) (periodAbel_kernel_product_integrable hs ha hi)
  simp only [intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ x in Ioo 0 s, ∫ v in Ioo 0 s, a v*periodAbelKernel (x-v) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      exact (periodAbel_kernel_lower_slice ⟨hx.1,hx.2.le⟩ a).symm
    _ = ∫ v in Ioo 0 s, ∫ x in Ioo 0 s, a v*periodAbelKernel (x-v) := h.symm
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro v hv
      change (∫ x in Ioo 0 s, a v*periodAbelKernel (x-v)) = a v*(2*sqrt (s-v))
      rw [integral_const_mul, (periodAbelKernel_upper_slice hv).2]

theorem periodAbel_kernel_density_integrable {s : ℝ} (hs : 0 ≤ s) {a : ℝ → ℝ}
    (ha : Measurable a) (hi : IntegrableOn a (Ioo 0 s)) :
    IntervalIntegrable (fun x => ∫ v in (0:ℝ)..x, a v/sqrt (x-v)) volume 0 s := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs]
  apply (periodAbel_kernel_product_integrable hs ha hi).integral_prod_right.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=s))] with x hx
  exact periodAbel_kernel_lower_slice ⟨hx.1,hx.2.le⟩ a

end

end PersymmetricExtremals.Chains.SineContinuum
