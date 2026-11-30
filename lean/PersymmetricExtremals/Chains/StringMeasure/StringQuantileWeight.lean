import PersymmetricExtremals.Chains.StringMeasure.WeightedQuantile
import Mathlib.MeasureTheory.Integral.Prod

namespace PersymmetricExtremals.Chains.StringMeasure

open Set MeasureTheory GroundState
open scoped ENNReal

noncomputable section

variable (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

private theorem stringDensity_integrable : Integrable (stringDensity m hm hc) := by
  refine ⟨(stringDensity_measurable m hm hc).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (stringDensity_nonneg m hm hc))).2 ?_⟩
  have h := measure_univ (μ := stringMeasure m hm hc)
  rw [stringMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [h]
  exact ENNReal.one_lt_top

private theorem stringDensity_abs_mul_integrable (x : ℝ) :
    Integrable (fun y => |x-y| * stringDensity m hm hc y) := by
  have h := (stringDensity_compact m hm hc)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp h.isBounded
  have hmabs : Measurable (fun y : ℝ => |x-y|) := by fun_prop
  refine ((stringDensity_integrable m hm hc).const_mul (|x|+max R 0)).mono'
    (hmabs.mul (stringDensity_measurable m hm hc)).aestronglyMeasurable ?_
  filter_upwards with y
  by_cases hy : stringDensity m hm hc y = 0
  · simp [hy]
  · have hbound : |y| ≤ R := by
      simpa [Real.dist_eq] using hR (subset_tsupport (stringDensity m hm hc) hy)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (stringDensity_nonneg m hm hc y))]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add_right (hbound.trans (le_max_left _ _)) _))
      (stringDensity_nonneg m hm hc y)

private theorem meanDistance_density_integral_eq :
    (∫ x, ∫ y, |x-y| * stringDensity m hm hc x * stringDensity m hm hc y) =
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal |x-y| ∂stringMeasure m hm hc ∂stringMeasure m hm hc).toReal := by
  let ρ := stringDensity m hm hc
  have hρ : Measurable ρ := stringDensity_measurable m hm hc
  have hρn : ∀ x, 0 ≤ ρ x := stringDensity_nonneg m hm hc
  have hmRaw : Measurable (fun q : ℝ × ℝ => ρ q.1 * (|q.1-q.2| * ρ q.2)) := by
    have hmabs : Measurable (fun q : ℝ × ℝ => |q.1-q.2|) := by fun_prop
    exact (hρ.comp measurable_fst).mul (hmabs.mul (hρ.comp measurable_snd))
  have hxRaw (x : ℝ) : Integrable (fun y => ρ x * (|x-y| * ρ y)) :=
    (stringDensity_abs_mul_integrable m hm hc x).const_mul (ρ x)
  have hraw (x y : ℝ) : 0 ≤ ρ x * (|x-y| * ρ y) :=
    mul_nonneg (hρn x) (mul_nonneg (abs_nonneg _) (hρn y))
  calc
    _ = ∫ x, ∫ y, ρ x * (|x-y| * ρ y) := by
      apply integral_congr_ae
      filter_upwards with x
      apply integral_congr_ae
      filter_upwards with y
      dsimp [ρ]
      ring
    _ = (∫⁻ x, ENNReal.ofReal (∫ y, ρ x * (|x-y| * ρ y))).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae]
      · exact Filter.Eventually.of_forall (fun x => integral_nonneg (hraw x))
      · exact hmRaw.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    _ = _ := by
      congr 1
      have hdist : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal |q.1-q.2|) := by fun_prop
      rw [stringMeasure, lintegral_withDensity_eq_lintegral_mul _ hρ.ennreal_ofReal hdist.lintegral_prod_right']
      apply lintegral_congr
      intro x
      change ENNReal.ofReal (∫ y, ρ x * (|x-y| * ρ y)) = ENNReal.ofReal (ρ x) *
        ∫⁻ y, ENNReal.ofReal |x-y| ∂volume.withDensity (fun v => ENNReal.ofReal (ρ v))
      rw [ofReal_integral_eq_lintegral_ofReal (hxRaw x) (Filter.Eventually.of_forall (hraw x)),
        lintegral_withDensity_eq_lintegral_mul _ hρ.ennreal_ofReal
          (by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal |x-y|)),
        ← lintegral_const_mul _ (hρ.ennreal_ofReal.mul (by fun_prop))]
      apply lintegral_congr
      intro y
      rw [ENNReal.ofReal_mul (hρn x), ENNReal.ofReal_mul (abs_nonneg (x-y))]
      ac_rfl

theorem stringWeightedQuantileMass_eq :
    (∫⁻ p, quantileWeight p ∂quantileMeasure (stringMeasure m hm hc)).toReal =
      halfMeanDistance m hm hc := by
  have h := congrArg ENNReal.toReal (quantileWeight_mass (μ := stringMeasure m hm hc))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← meanDistance_density_integral_eq m hm hc] at h
  unfold halfMeanDistance
  linarith

end
end PersymmetricExtremals.Chains.StringMeasure
