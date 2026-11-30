import PersymmetricExtremals.Chains.StringMeasure.StringBridgeReduction
import PersymmetricExtremals.Chains.StringMeasure.QuantileGaps
import Mathlib.Topology.EMetricSpace.BoundedVariation

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Filter Function Set
open scoped ENNReal Interval Topology

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem stringStieltjes_weighted_integral (a : ℝ → ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (∫ t in s, a t ∂quantileMeasure (stringMeasure m hm hc)) =
      halfMeanDistance m hm hc *
        (∫ t in s, a t / bridgeWeight t^2 ∂stringTheta m hm hc) := by
  let ν := quantileMeasure (stringMeasure m hm hc)
  let b := halfMeanDistance m hm hc
  have hb : 0 < b := string_halfMeanDistance_pos m hm hc
  have hW : Measurable (fun t => ENNReal.ofReal (bridgeWeight t^2)) := by
    unfold bridgeWeight
    fun_prop
  rw [← integral_indicator hs,← integral_indicator hs,stringTheta_literal_formula,
    integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hb.le,smul_eq_mul,
    ← mul_assoc,show b*b⁻¹ = 1 from mul_inv_cancel₀ hb.ne',one_mul]
  rw [integral_withDensity_eq_integral_toReal_smul hW
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  have hν : ∀ᵐ t ∂ν, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hν] with t ht
  rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  by_cases hts : t ∈ s
  · rw [indicator_of_mem hts,indicator_of_mem hts,
      mul_div_cancel₀ _ (pow_ne_zero _ (bridgeWeight_pos ht).ne')]
  · rw [indicator_of_notMem hts,indicator_of_notMem hts,mul_zero]

theorem freeString_on_quantile_gap {τ : ℝ} {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ r : ℝ, stringQuantile m hm hc p ≤ r ∧
      Tendsto (stringQuantile m hm hc) (𝓝[>] p) (𝓝 r) ∧
      ∀ y ∈ Icc (stringQuantile m hm hc p) r,
        f y-f (stringQuantile m hm hc p) =
          -τ*stringQuantilePrimitive m hm hc f p*(y-stringQuantile m hm hc p) := by
  let Y := stringQuantile m hm hc
  let F := (cdf (stringMeasure m hm hc) : ℝ → ℝ)
  let a := stringQuantilePrimitive m hm hc f
  obtain ⟨r,hr,hgap,hlim⟩ := stringQuantile_plateau m hm hc hp
  refine ⟨r,hr,hlim,fun y hy => ?_⟩
  have hd (z : ℝ) (hz : z ∈ uIcc (Y p) y) : HasDerivAt f (-τ*a p) z := by
    rw [uIcc_of_le hy.1] at hz
    have hZ : F z = p := by
      change z ∈ F ⁻¹' {p}
      rw [hgap]
      exact ⟨hz.1,hz.2.trans hy.2⟩
    have hD := (hf.differentiable z).hasDerivAt
    rw [freeString_derivative_cumulative m hm hc hf] at hD
    change HasDerivAt f (-τ*a (F z)) z at hD
    rwa [hZ] at hD
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_const (c := -τ*a p))
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hI
  exact hI.symm

theorem freeString_quantile_slope_BV {τ : ℝ} (hτ : τ ≠ 0) {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) :
    BoundedVariationOn (fun p => f (stringQuantile m hm hc p)) (Ioo (0:ℝ) 1) := by
  let Y := stringQuantile m hm hc
  let F := (cdf (stringMeasure m hm hc) : ℝ → ℝ)
  let a := stringQuantilePrimitive m hm hc f
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1 hf.bounded
  have hMb (y : ℝ) : |f y| ≤ M := by
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hM (mem_range_self y)
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hMb 0)
  let L : NNReal := ⟨|τ| * M,mul_nonneg (abs_nonneg τ) hM₀⟩
  have hfL : LipschitzWith L f := by
    apply lipschitzWith_of_nnnorm_deriv_le hf.differentiable
    intro y
    change ‖deriv f y‖ ≤ |τ| * M
    rw [Real.norm_eq_abs,freeString_derivative_cumulative m hm hc hf,abs_mul,abs_neg]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg τ)
    have hp : F y ∈ Icc (0:ℝ) 1 := ⟨cdf_nonneg _ _,cdf_le_one _ _⟩
    exact (freeString_primitive_bound m hm hc hτ hf hp hMb).trans
      ((mul_le_mul_of_nonneg_left ((min_le_left (F y) (1-F y)).trans hp.2) hM₀).trans_eq (mul_one M))
  have hY : MonotoneOn Y (Ioo (0:ℝ) 1) := quantile_strictMonoOn.monotoneOn
  obtain ⟨l,r,hl,hr⟩ := stringCDF_saturated m hm hc
  have hYb (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : |Y p| ≤ max |l| |r| := by
    have hL : l ≤ Y p := by
      by_contra! hlt
      have h := (quantile_le_iff hp).1 hlt.le
      rw [hl] at h
      exact hp.1.not_ge h
    have hR : Y p ≤ r := (quantile_le_iff hp).2 (hr.symm ▸ hp.2.le)
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le l).trans hL),
      hR.trans ((le_abs_self r).trans (le_max_right _ _))⟩
  exact hfL.comp_boundedVariationOn (hY.boundedVariationOn hYb)

theorem stringQuantile_continuousAt_of_atom_zero {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hz : stringTheta m hm hc {p} = 0) : ContinuousAt (stringQuantile m hm hc) p := by
  let Y := stringQuantile m hm hc
  obtain ⟨r,hr,hLim,_,hθ⟩ := stringQuantile_atom m hm hc hp
  have hProd : bridgeWeight p^2 / halfMeanDistance m hm hc * (r-Y p) = 0 := by
    rw [← hθ,measureReal_def,hz,ENNReal.toReal_zero]
  have hw := div_pos (sq_pos_of_pos (bridgeWeight_pos hp)) (string_halfMeanDistance_pos m hm hc)
  have hR : r = Y p := sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left hw.ne')
  have hL : ContinuousWithinAt Y (Ioc 0 p) p := quantile_leftContinuous hp
  have hE : Ioc 0 p =ᶠ[𝓝 p] Iic p := by
    filter_upwards [Ioi_mem_nhds hp.1] with x hx
    apply propext
    exact ⟨And.right,fun h => ⟨hx,h⟩⟩
  apply continuousAt_iff_continuous_left_right.2
  refine ⟨hL.congr_set hE,continuousWithinAt_Ioi_iff_Ici.mp ?_⟩
  rwa [hR] at hLim

theorem freeString_primitive_derivative_of_atom_zero {τ : ℝ} {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hz : stringTheta m hm hc {p} = 0) :
    HasDerivAt (stringQuantilePrimitive m hm hc f) (f (stringQuantile m hm hc p)) p := by
  let Y := stringQuantile m hm hc
  let g := f ∘ Y
  let G := (Ioo (0:ℝ) 1).indicator g
  have hQ := stringQuantile_continuousAt_of_atom_zero m hm hc hp hz
  have hgC : ContinuousAt g p := hf.differentiable.continuous.continuousAt.comp hQ
  have hGg : G =ᶠ[𝓝 p] g := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq using indicator_of_mem hq g
  have hGC := hgC.congr_of_eventuallyEq hGg
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioo).2
    (freeString_pulledBack_integrable m hm hc hf)
  have he : stringQuantilePrimitive m hm hc f =ᶠ[𝓝 p] fun q => ∫ t in (0:ℝ)..q, G t := by
    filter_upwards [Ioi_mem_nhds hp.1] with q hq
    rw [freeString_primitive_as_intervalIntegral m hm hc hf,
      intervalIntegral.integral_of_le hq.le,intervalIntegral.integral_of_le hq.le]
    change (∫ t in Ioc (0:ℝ) q, g t ∂volume.restrict (Ioo (0:ℝ) 1)) = _
    unfold G
    rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioc,inter_comm]
  have hD := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable (a := 0) (b := p))
    hG.aestronglyMeasurable.stronglyMeasurableAtFilter hGC
  have h := hD.congr_of_eventuallyEq he
  simpa only [G,indicator_of_mem hp,g,Function.comp_apply,Y] using h

end
end PersymmetricExtremals.Chains.StringMeasure
