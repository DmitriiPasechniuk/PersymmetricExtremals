import PersymmetricExtremals.Chains.StringMeasure.StringPrimitiveBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Filter Set
open scoped Interval

noncomputable section

theorem quantileMeasure_setIntegral_Ico {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ t in Ico p q, g t ∂quantileMeasure μ) =
      ∫ y in Ico (quantile μ p) (quantile μ q), g (cdf μ y) := by
  have hsub : Ico p q ⊆ Ioo (0:ℝ) 1 :=
    fun _ hy => ⟨hp.1.trans_le hy.1,hy.2.trans hq.2⟩
  rw [quantileMeasure,Measure.restrict_restrict measurableSet_Ico,inter_eq_left.mpr hsub,
    setIntegral_map measurableSet_Ico hg.aestronglyMeasurable
      (cdf_continuous (μ := μ)).measurable.aemeasurable,
    cdf_preimage_Ico hp hq]

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem freeString_primitive_as_intervalIntegral {τ : ℝ} {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) (p : ℝ) :
    stringQuantilePrimitive m hm hc f p =
      ∫ q in (0:ℝ)..p, f (stringQuantile m hm hc q) ∂unitMeasure := by
  let g (q : ℝ) := f (stringQuantile m hm hc q)
  have hgI : Integrable g unitMeasure := freeString_pulledBack_integrable m hm hc hf
  let : NullSingletonClass unitMeasure := by unfold unitMeasure; infer_instance
  have h := intervalIntegral.integral_Iio_sub_Iio' (a := (0:ℝ)) (b := p)
    hgI.integrableOn hgI.integrableOn
  rw [← integral_Iic_eq_integral_Iio,← integral_Iic_eq_integral_Iio] at h
  change stringQuantilePrimitive m hm hc f p - stringQuantilePrimitive m hm hc f 0 = _ at h
  rwa [stringQuantilePrimitive_zero m hm hc f,sub_zero] at h

theorem freeString_primitive_continuous {τ : ℝ} {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) : Continuous (stringQuantilePrimitive m hm hc f) := by
  let g (q : ℝ) := f (stringQuantile m hm hc q)
  have hgI : Integrable g unitMeasure := freeString_pulledBack_integrable m hm hc hf
  let : NullSingletonClass unitMeasure := by unfold unitMeasure; infer_instance
  rw [show stringQuantilePrimitive m hm hc f =
    (fun p => ∫ q in (0:ℝ)..p, g q ∂unitMeasure) from
    funext (freeString_primitive_as_intervalIntegral m hm hc hf)]
  exact hgI.continuous_primitive 0

theorem freeString_primitive_derivative_ae {τ : ℝ} {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) :
    ∀ᵐ p ∂unitMeasure, HasDerivAt (stringQuantilePrimitive m hm hc f)
      (f (stringQuantile m hm hc p)) p := by
  let a := stringQuantilePrimitive m hm hc f
  let g (q : ℝ) := f (stringQuantile m hm hc q)
  let G := (Ioo (0:ℝ) 1).indicator g
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioo).2
    (freeString_pulledBack_integrable m hm hc hf)
  have hPrim (q : ℝ) : a q = ∫ s in Iic q, G s := by
    change (∫ s in Iic q, g s ∂volume.restrict (Ioo (0:ℝ) 1)) = _
    unfold G
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Iic,inter_comm]
  have ha : a = fun q => ∫ s in (0:ℝ)..q, G s := by
    funext q
    have h := intervalIntegral.integral_Iio_sub_Iio' (a := (0:ℝ)) (b := q)
      hG.integrableOn hG.integrableOn
    rw [← integral_Iic_eq_integral_Iio,← integral_Iic_eq_integral_Iio,← hPrim q,← hPrim 0] at h
    have h0 : a 0 = 0 := stringQuantilePrimitive_zero m hm hc f
    rwa [h0,sub_zero] at h
  have hAC : unitMeasure ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hD := hAC.ae_le (LocallyIntegrable.ae_hasDerivAt_integral hG.locallyIntegrable)
  filter_upwards [hD,ae_restrict_mem (μ := volume) measurableSet_Ioo] with q hq hqI
  have h := hq 0
  rw [← ha] at h
  simpa only [G,indicator_of_mem hqI] using h

/-- In quantile coordinates, the change of slope of the primitive includes
the whole gap at a jump, in the left-continuous Stieltjes interval. -/
theorem freeString_quantile_difference {τ : ℝ} {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo (0:ℝ) 1) (hpq : p ≤ q) :
    f (stringQuantile m hm hc q)-f (stringQuantile m hm hc p) =
      -τ * ∫ t in Ico p q, stringQuantilePrimitive m hm hc f t
        ∂quantileMeasure (stringMeasure m hm hc) := by
  let Y := stringQuantile m hm hc
  let a := stringQuantilePrimitive m hm hc f
  let F := (cdf (stringMeasure m hm hc) : ℝ → ℝ)
  have hdC := locallyAC_continuous hf.locallyAC
  have hint := intervalIntegral.integral_deriv_eq_sub
    (fun x _ => hf.differentiable x) (hdC.intervalIntegrable (Y p) (Y q))
  have hY : Y p ≤ Y q := quantile_strictMonoOn.monotoneOn hp hq hpq
  calc
    _ = ∫ x in (Y p)..(Y q), deriv f x := hint.symm
    _ = -τ * ∫ x in (Y p)..(Y q), a (F x) := by
      simp_rw [freeString_derivative_cumulative m hm hc hf,intervalIntegral.integral_const_mul]
      rfl
    _ = -τ * ∫ x in Ico (Y p) (Y q), a (F x) := by
      rw [intervalIntegral.integral_of_le hY,integral_Ico_eq_integral_Ioc]
    _ = _ := by
      congr 1
      exact (quantileMeasure_setIntegral_Ico hp hq
        (freeString_primitive_continuous m hm hc hf).measurable).symm

theorem freeString_primitive_integrable_stieltjes {τ : ℝ} (hτ : τ ≠ 0) {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) :
    Integrable (stringQuantilePrimitive m hm hc f) (quantileMeasure (stringMeasure m hm hc)) := by
  let ν := quantileMeasure (stringMeasure m hm hc)
  let := stringQuantileMeasure_finite m hm hc
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1 hf.bounded
  have hMb (y : ℝ) : |f y| ≤ M := by
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hM (mem_range_self y)
  have hM₀ : 0 ≤ M := (abs_nonneg (f 0)).trans (hMb 0)
  have hν : ∀ᵐ p ∂ν, p ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hbound : ∀ᵐ p ∂ν, ‖stringQuantilePrimitive m hm hc f p‖ ≤ M := by
    filter_upwards [hν] with p hp
    rw [Real.norm_eq_abs]
    apply (freeString_primitive_bound m hm hc hτ hf (Ioo_subset_Icc_self hp) hMb).trans
    exact mul_le_of_le_one_right hM₀ ((min_le_left p (1-p)).trans hp.2.le)
  exact memLp_one_iff_integrable.1 (MemLp.of_bound
    (freeString_primitive_continuous m hm hc hf).aestronglyMeasurable M hbound)

/-- The slope of the primitive on the probability interval is the cumulative
Stieltjes integral with the left endpoint convention. -/
theorem freeString_quantile_slope_formula {τ : ℝ} (hτ : τ ≠ 0) {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) :
    ∃ C : ℝ, ∀ p ∈ Ioo (0:ℝ) 1, f (stringQuantile m hm hc p) =
      C - τ * ∫ t in Iio p, stringQuantilePrimitive m hm hc f t
        ∂quantileMeasure (stringMeasure m hm hc) := by
  let a := stringQuantilePrimitive m hm hc f
  let Y := stringQuantile m hm hc
  let ν := quantileMeasure (stringMeasure m hm hc)
  let A (x : ℝ) := ∫ t in Iio x, a t ∂ν
  let z := (1/2:ℝ)
  have hz : z ∈ Ioo (0:ℝ) 1 := by simp only [z,mem_Ioo]; norm_num
  have hA : Integrable a ν := freeString_primitive_integrable_stieltjes m hm hc hτ hf
  refine ⟨f (Y z) + τ*A z,fun p hp =>?_⟩
  rcases le_total z p with h | h
  · have hF := freeString_quantile_difference m hm hc hf hz hp h
    have hI := intervalIntegral.integral_Iio_sub_Iio hA.integrableOn h
    change A p - A z = (∫ t in Ico z p, a t ∂ν) at hI
    change f (Y p)-f (Y z) = -τ * ∫ t in Ico z p, a t ∂ν at hF
    rw [← hI] at hF
    change f (Y p) = _
    linear_combination hF
  · have hF := freeString_quantile_difference m hm hc hf hp hz h
    have hI := intervalIntegral.integral_Iio_sub_Iio hA.integrableOn h
    change A z - A p = (∫ t in Ico p z, a t ∂ν) at hI
    change f (Y z)-f (Y p) = -τ * ∫ t in Ico p z, a t ∂ν at hF
    rw [← hI] at hF
    change f (Y p) = _
    linear_combination -hF

end
end PersymmetricExtremals.Chains.StringMeasure
