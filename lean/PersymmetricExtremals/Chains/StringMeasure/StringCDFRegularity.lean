import PersymmetricExtremals.Chains.StringMeasure.QuantileDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

noncomputable section

private theorem quantile_at_cdf_of_derivative_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {y d : ℝ} (hp : cdf μ y ∈ Ioo (0:ℝ) 1)
    (hd : HasDerivAt (cdf μ : ℝ → ℝ) d y) (hpos : 0 < d) :
    quantile μ (cdf μ y) = y := by
  let z := quantile μ (cdf μ y)
  have hle : z ≤ y := (quantile_le_iff hp).2 le_rfl
  apply le_antisymm hle
  by_contra! hlt
  have hEq : EqOn (cdf μ : ℝ → ℝ) (fun _ => cdf μ y) (Icc z y) := by
    intro x hx
    have hA := monotone_cdf μ hx.1
    change cdf μ (quantile μ (cdf μ y)) ≤ cdf μ x at hA
    rw [cdf_quantile hp] at hA
    exact le_antisymm (monotone_cdf μ hx.2) hA
  have hy : y ∈ Icc z y := ⟨hle,le_rfl⟩
  have hzero : HasDerivWithinAt (cdf μ : ℝ → ℝ) 0 (Icc z y) y :=
    (hasDerivAt_const y (cdf μ y)).hasDerivWithinAt.congr hEq (hEq hy)
  have hUni := uniqueDiffOn_Icc hlt y hy
  exact hpos.ne' ((hd.hasDerivWithinAt.derivWithin hUni).symm.trans (hzero.derivWithin hUni))

theorem stringQuantile_cdf_ae (m : PackingDensity) (hm : 0 < ∫ x, m.value x)
    (hc : HasCompactSupport m.value) :
    ∀ᵐ y ∂stringMeasure m hm hc,
      stringQuantile m hm hc (cdf (stringMeasure m hm hc) y) = y := by
  let μ := stringMeasure m hm hc
  let F := (cdf μ : ℝ → ℝ)
  have hμ : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hU : ∀ᵐ q ∂μ.map F, q ∈ Ioo (0:ℝ) 1 := by
    change ∀ᵐ q ∂μ.map (cdf μ : ℝ → ℝ), q ∈ Ioo (0:ℝ) 1
    rw [cdf_map_unitMeasure]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ae_of_ae_map (cdf_continuous (μ := μ)).measurable.aemeasurable hU,
    hμ.ae_le (stringCDF_hasDerivAt_ae m hm hc),stringDensity_positive_ae m hm hc]
    with y hy hD hPos
  exact quantile_at_cdf_of_derivative_pos hy hD hPos

theorem stringCDF_locallyAC (m : PackingDensity) (hm : 0 < ∫ x, m.value x)
    (hc : HasCompactSupport m.value) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (cdf (stringMeasure m hm hc) : ℝ → ℝ) a b := by
  let ρ := stringDensity m hm hc
  let F := (cdf (stringMeasure m hm hc) : ℝ → ℝ)
  have hρ : Integrable ρ := by
    refine ⟨(stringDensity_measurable m hm hc).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (stringDensity_nonneg m hm hc))).2 ?_⟩
    have h := measure_univ (μ := stringMeasure m hm hc)
    rw [stringMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    change (∫⁻ y, ENNReal.ofReal (stringDensity m hm hc y)) < ∞
    rw [h]
    exact ENNReal.one_lt_top
  have hP := (hρ.intervalIntegrable (a := a) (b := b)).absolutelyContinuousOnInterval_intervalIntegral
    (c := a) left_mem_uIcc
  have hC : AbsolutelyContinuousOnInterval (fun _ : ℝ => F a) a b :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => F a)).contDiffOn.absolutelyContinuousOnInterval
  change AbsolutelyContinuousOnInterval F a b
  refine (hC.fun_add hP).congr ?_
  intro y _
  have h := intervalIntegral.integral_Iio_sub_Iio' (a := a) (b := y) hρ.integrableOn hρ.integrableOn
  rw [← integral_Iic_eq_integral_Iio,← integral_Iic_eq_integral_Iio,
    ← stringCDF_eq_integral m hm hc y,← stringCDF_eq_integral m hm hc a] at h
  change F a + (∫ x in a..y, ρ x) = F y
  rw [← h]
  change F a + (F y-F a) = F y
  ring

/-- The cumulative Stieltjes integral is pulled back to the whole left
ray ending at the left-continuous quantile. -/
theorem quantileMeasure_integral_below {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {a : ℝ → ℝ}
    (hA : Measurable a) (hzero : a 0 = 0) :
    (∫ t in Iio p, a t ∂quantileMeasure μ) =
      ∫ y in Iic (quantile μ p), a (cdf μ y) := by
  let F := (cdf μ : ℝ → ℝ)
  let z := quantile μ p
  let U := Iio p ∩ Ioo (0:ℝ) 1
  have hU : MeasurableSet U := measurableSet_Iio.inter measurableSet_Ioo
  have hF := (cdf_continuous (μ := μ)).measurable
  rw [quantileMeasure,Measure.restrict_restrict measurableSet_Iio]
  change (∫ t in U, a t ∂volume.map F) = _
  rw [setIntegral_map hU hA.aestronglyMeasurable hF.aemeasurable,
    ← integral_indicator (hF hU),← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne volume z] with y hy
  change (F ⁻¹' U).indicator (a ∘ F) y = (Iic z).indicator (a ∘ F) y
  rcases lt_or_gt_of_ne hy with h | h
  · have hF₁ : F y < p := lt_of_not_ge fun h' => h.not_ge ((quantile_le_iff hp).2 h')
    rw [indicator_of_mem (show y ∈ Iic z from h.le)]
    rcases eq_or_lt_of_le (cdf_nonneg μ y) with h0 | h0
    · have hFy : F y = 0 := h0.symm
      have hyU : y ∉ F ⁻¹' U := fun h' => h'.2.1.ne' hFy
      rw [indicator_of_notMem hyU,Function.comp_apply,hFy,hzero]
    · have hyU : y ∈ F ⁻¹' U := ⟨hF₁,h0,hF₁.trans hp.2⟩
      rw [indicator_of_mem hyU]
  · have hF₁ : p ≤ F y := (quantile_le_iff hp).1 h.le
    rw [indicator_of_notMem (show y ∉ Iic z from h.not_ge),
      indicator_of_notMem (show y ∉ F ⁻¹' U from fun h' => hF₁.not_gt h'.1)]

end
end PersymmetricExtremals.Chains.StringMeasure
