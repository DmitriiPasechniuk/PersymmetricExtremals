import PersymmetricExtremals.Chains.StringMeasure.MeanDistance
import PersymmetricExtremals.Chains.StringMeasure.Bridge

namespace PersymmetricExtremals.Chains.StringMeasure

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The weight multiplying the Stieltjes length measure. -/
def quantileWeight (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal (p * (1-p))

theorem quantileWeight_measurable : Measurable quantileWeight := by
  unfold quantileWeight
  fun_prop

private theorem quantileWeight_indicator :
    (Ioo (0 : ℝ) 1).indicator quantileWeight = quantileWeight := by
  funext p
  by_cases hp : p ∈ Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hp]
  · rw [Set.indicator_of_notMem hp, quantileWeight, eq_comm, ENNReal.ofReal_eq_zero]
    by_cases hp' : 0 < p
    · have h : 1 ≤ p := le_of_not_gt (fun h => hp ⟨hp',h⟩)
      exact mul_nonpos_of_nonneg_of_nonpos hp'.le (sub_nonpos.mpr h)
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp') (by linarith [le_of_not_gt hp'])

/-- The normalization of the weighted quantile is half the mean distance. -/
theorem quantileWeight_mass {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    2 * (∫⁻ p, quantileWeight p ∂quantileMeasure μ) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal |x - y| ∂μ ∂μ := by
  rw [quantileMeasure, ← lintegral_indicator measurableSet_Ioo, quantileWeight_indicator,
    lintegral_map quantileWeight_measurable (cdf_continuous (μ := μ)).measurable,
    cdf_meanDistance]
  rfl

theorem quantileWeight_le_one (p : ℝ) : quantileWeight p ≤ 1 := by
  unfold quantileWeight
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (p - (1/2 : ℝ))]

theorem quantileWeight_mass_finite {μ : Measure ℝ} [IsFiniteMeasure (quantileMeasure μ)] :
    (∫⁻ p, quantileWeight p ∂quantileMeasure μ) < ∞ := by
  exact (lintegral_mono quantileWeight_le_one).trans_lt (by simp [measure_lt_top])

/-- The mass of the weighted quantile is positive for any atomless probability. -/
theorem quantileWeight_mass_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    0 < ∫⁻ p, quantileWeight p ∂quantileMeasure μ := by
  have ha : (1/4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hb : (3/4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hm : quantileMeasure μ (Ico (1/4 : ℝ) (3/4)) ≠ 0 := by
    rw [quantileMeasure_Ico ha hb]
    exact (ENNReal.ofReal_pos.mpr
      (sub_pos.mpr (quantile_strictMonoOn ha hb (by norm_num)))).ne'
  have hmono (p : ℝ) :
      (Ico (1/4 : ℝ) (3/4)).indicator (fun _ => ENNReal.ofReal (1/16)) p ≤ quantileWeight p := by
    by_cases hp : p ∈ Ico (1/4 : ℝ) (3/4)
    · rw [Set.indicator_of_mem hp, quantileWeight]
      apply ENNReal.ofReal_le_ofReal
      exact (show (1/16 : ℝ) = (1/4)*(1/4) by norm_num).le.trans
        (mul_le_mul hp.1 (by linarith [hp.2]) (by norm_num) (by linarith [hp.1]))
    · rw [Set.indicator_of_notMem hp]
      exact bot_le
  apply lt_of_lt_of_le _ (lintegral_mono hmono)
  rw [lintegral_indicator_const measurableSet_Ico]
  exact ENNReal.mul_pos (by simp) hm

open GroundState

variable (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

/-- The measure θ associated with the ground-state string. -/
def stringTheta : Measure ℝ :=
  (∫⁻ p, quantileWeight p ∂quantileMeasure (stringMeasure m hm hc))⁻¹ •
    (quantileMeasure (stringMeasure m hm hc)).withDensity quantileWeight

theorem stringQuantileMeasure_finite : IsFiniteMeasure (quantileMeasure (stringMeasure m hm hc)) := by
  obtain ⟨a,b,ha,hb⟩ := stringCDF_saturated m hm hc
  exact quantileMeasure_finite ha hb

theorem stringTheta_probability : IsProbabilityMeasure (stringTheta m hm hc) := by
  let := stringQuantileMeasure_finite m hm hc
  constructor
  rw [stringTheta, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel (quantileWeight_mass_pos (μ := stringMeasure m hm hc)).ne'
    quantileWeight_mass_finite.ne

end
end PersymmetricExtremals.Chains.StringMeasure
