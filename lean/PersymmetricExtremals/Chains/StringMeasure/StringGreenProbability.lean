import PersymmetricExtremals.Chains.StringMeasure.StringGreenPrimitive
import PersymmetricExtremals.Chains.StringMeasure.IntegratedBridgeCut

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Interval

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

def stringCenteredGreen (z y : ℝ) : ℝ :=
  coupling m*varpi m hm*stringExpGreen m hm hc y z - 1

private theorem density_integrable :
    Integrable (stringDensity m hm hc) := by
  let ρ := stringDensity m hm hc
  refine ⟨(stringDensity_measurable m hm hc).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (stringDensity_nonneg m hm hc))).2 ?_⟩
  have h := measure_univ (μ := stringMeasure m hm hc)
  rw [stringMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  change (∫⁻ y, ENNReal.ofReal (ρ y)) < ∞
  rw [h]
  exact ENNReal.one_lt_top

private theorem density_integral_one : (∫ y, stringDensity m hm hc y) = 1 := by
  have h := measure_univ (μ := stringMeasure m hm hc)
  rw [stringMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  have hI := integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (stringDensity_nonneg m hm hc))
    (density_integrable m hm hc).aestronglyMeasurable
  rw [hI,h,ENNReal.toReal_one]

theorem stringCenteredGreen_zero_mean (z : ℝ) :
    (∫ y, stringCenteredGreen m hm hc z y ∂stringMeasure m hm hc) = 0 := by
  let ρ := stringDensity m hm hc
  let V := stringGreenDoubleDerivative m hm hc z
  change (∫ y, stringCenteredGreen m hm hc z y ∂volume.withDensity (fun y => ENNReal.ofReal (ρ y))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (stringDensity_measurable m hm hc).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun y => (ENNReal.ofReal (ρ y)).toReal • stringCenteredGreen m hm hc z y) =
      fun y => V y-ρ y := by
    funext y
    rw [ENNReal.toReal_ofReal (stringDensity_nonneg m hm hc y),smul_eq_mul]
    unfold V ρ stringGreenDoubleDerivative stringCenteredGreen
    ring
  rw [he,integral_sub (stringGreenDoubleDerivative_integrable m hm hc z) (density_integrable m hm hc),
    (stringGreenSlope_cumulative m hm hc z).2,density_integral_one,sub_self]

theorem stringCenteredGreen_continuous (z : ℝ) :
    Continuous (stringCenteredGreen m hm hc z) :=
  (continuous_const.mul (stringExpGreen_continuous m hm hc z)).sub continuous_const

theorem stringCenteredGreen_bound (z : ℝ) :
    Bornology.IsBounded (range (stringCenteredGreen m hm hc z)) := by
  let D := stringExpGreenSlope m hm hc z
  let c := coupling m*varpi m hm
  obtain ⟨C,hC⟩ := stringExpGreen_is_primitive m hm hc z
  refine (Metric.isBounded_iff_subset_closedBall (0:ℝ)).2
    ⟨|c*C-1| + |c| * (∫ x, ‖D x‖), ?_⟩
  rintro _ ⟨y,rfl⟩
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,stringCenteredGreen,hC]
  change |c*(C+(∫ x in Iic y, D x))-1| ≤ _
  rw [show c*(C+(∫ x in Iic y, D x))-1 = (c*C-1)+c*(∫ x in Iic y, D x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply add_le_add_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hDI := stringExpGreenSlope_integrable m hm hc z
  rw [← integral_indicator measurableSet_Iic]
  exact integral_mono_ae (hDI.norm.indicator measurableSet_Iic) hDI.norm
    (Eventually.of_forall fun x => (indicator_le_self' fun x _ => norm_nonneg (D x)) x)

private theorem bridgeLinearCut_cdf (p : UnitPoint)
    (hp : stringTheta m hm hc {(p:ℝ)} = 0) (y : ℝ) :
    bridgeLinearCut p (cdf (stringMeasure m hm hc) y) =
      cdf (stringMeasure m hm hc) y-(if stringQuantile m hm hc p<y then 1 else 0) := by
  have he := lt_cdf_iff_of_theta_atom_zero m hm hc p.property hp y
  unfold bridgeLinearCut
  by_cases hy : stringQuantile m hm hc p<y
  · rw [ite_eq_left (he.mpr hy),ite_eq_left hy]
  · rw [ite_eq_right (fun h => hy (he.mp h)),ite_eq_right hy]

theorem stringGreenSlope_centered_probability (p : UnitPoint)
    (hp : stringTheta m hm hc {(p:ℝ)} = 0) :
    let F := (cdf (stringMeasure m hm hc) : ℝ → ℝ)
    let z := stringQuantile m hm hc p
    let f := stringCenteredGreen m hm hc z
    let a := stringQuantilePrimitive m hm hc f
    ∀ y : ℝ, stringExpGreenSlope m hm hc z y = bridgeLinearCut p (F y)+a (F y) := by
  intro F z f a y
  let V := stringGreenDoubleDerivative m hm hc z
  let ρ := stringDensity m hm hc
  have he := stringQuantilePrimitive_at_cdf m hm hc f (stringCenteredGreen_continuous m hm hc z) y
  change a (F y) = ∫ x in Iic y, ρ x*f x at he
  have hab : (fun x => ρ x*f x) = fun x => V x-ρ x := by
    funext x
    unfold V ρ f stringGreenDoubleDerivative stringCenteredGreen
    ring
  rw [hab,integral_sub (stringGreenDoubleDerivative_integrable m hm hc z).integrableOn
    (density_integrable m hm hc).integrableOn,← stringCDF_eq_integral m hm hc y] at he
  have hs := (stringGreenSlope_cumulative m hm hc z).1 y
  have hcut : bridgeLinearCut p (F y) = F y-(if z<y then 1 else 0) :=
    bridgeLinearCut_cdf m hm hc p hp y
  rw [hs,hcut,he]
  change _ = F y - _ + (_ - F y)
  ring

/-- Centering a Green column by its total mass gives an integral of the
physical derivative against each non-atomic probability cut. -/
theorem stringCenteredGreen_at_quantile (z : ℝ) (q : UnitPoint)
    (hq : stringTheta m hm hc {(q:ℝ)} = 0) :
    let F := (cdf (stringMeasure m hm hc) : ℝ → ℝ)
    let D := stringExpGreenSlope m hm hc z
    stringCenteredGreen m hm hc z (stringQuantile m hm hc q) =
      (coupling m*varpi m hm)*∫ y, D y*bridgeLinearCut q (F y) := by
  intro F D
  let μ := stringMeasure m hm hc
  let c := coupling m*varpi m hm
  let f := stringCenteredGreen m hm hc z
  let Y := stringQuantile m hm hc
  obtain ⟨C,hC⟩ := stringExpGreen_is_primitive m hm hc z
  have hD : Integrable D := stringExpGreenSlope_integrable m hm hc z
  have hF (y : ℝ) : f y = (c*C-1)+∫ x in Iic y, c*D x := by
    unfold f stringCenteredGreen
    rw [hC,integral_const_mul]
    change c*(C+(∫ x in Iic y,D x))-1 = _
    ring
  have hcut := probability_primitive_centered (μ := μ) (hD.const_mul c) (c*C-1) (Y q)
  simp_rw [← hF] at hcut
  rw [stringCenteredGreen_zero_mean m hm hc z,sub_zero] at hcut
  change f (Y q) = c*∫ y, D y*bridgeLinearCut q (F y)
  rw [hcut,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change (c*D y)*(F y-(if Y q<y then 1 else 0)) = c*(D y * bridgeLinearCut q (F y))
  rw [show bridgeLinearCut q (F y) = F y-(if Y q<y then 1 else 0) from bridgeLinearCut_cdf m hm hc q hq y,
    mul_assoc]

end
end PersymmetricExtremals.Chains.StringMeasure
