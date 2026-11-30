import PersymmetricExtremals.Chains.StringMeasure.StringExpGreenFlux
import PersymmetricExtremals.Chains.StringMeasure.StringCDFRegularity

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory Filter Set Real
open scoped ENNReal Interval Topology

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

/-- The regular part of the second derivative at a fixed Green source. -/
def stringGreenDoubleDerivative (z y : ℝ) : ℝ :=
  coupling m*varpi m hm*stringDensity m hm hc y*stringExpGreen m hm hc y z

theorem stringGreenDoubleDerivative_integrable (z : ℝ) :
    Integrable (stringGreenDoubleDerivative m hm hc z) := by
  let ρ := stringDensity m hm hc
  let G (x : ℝ) := stringExpGreen m hm hc x z
  let c := coupling m*varpi m hm
  have hρM : Measurable ρ := stringDensity_measurable m hm hc
  have hρI : Integrable ρ := by
    refine ⟨hρM.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (stringDensity_nonneg m hm hc))).2 ?_⟩
    have h := measure_univ (μ := stringMeasure m hm hc)
    rw [stringMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    change (∫⁻ y, ENNReal.ofReal (ρ y)) < ∞
    rw [h]
    exact ENNReal.one_lt_top
  obtain ⟨A,B,_,_,hL,hR⟩ := stringExpGreen_free_ends m hm hc z
  have hG : Continuous G := stringExpGreen_continuous m hm hc z
  have hGB : Bornology.IsBounded (G '' Icc A B) :=
    (isCompact_Icc.image hG).isBounded
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1 hGB
  let g := (Icc A B).indicator G
  have hBound (y : ℝ) : ‖g y‖ ≤ max 0 M := by
    by_cases hy : y ∈ Icc A B
    · have h := hM (mem_image_of_mem G hy)
      have hm : ‖G y‖ ≤ M := by
        simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,Real.norm_eq_abs] using h
      rw [show g y = G y from indicator_of_mem hy _]
      exact hm.trans (le_max_right 0 M)
    · rw [show g y = 0 from indicator_of_notMem hy _,norm_zero]
      exact le_max_left 0 M
  have hI : Integrable (fun y => g y*ρ y) := hρI.bdd_mul
    (hG.measurable.indicator measurableSet_Icc).aestronglyMeasurable
    (Eventually.of_forall hBound)
  have he (y : ℝ) : ρ y*G y = g y*ρ y := by
    by_cases hy : y ∈ Icc A B
    · rw [show g y = G y from indicator_of_mem hy _,mul_comm]
    · have hz : ρ y = 0 := by
        by_contra hn
        exact hy ⟨le_of_not_gt fun h => hn (hL y h.le).1,
          le_of_not_gt fun h => hn (hR y h.le).1⟩
      rw [hz,zero_mul,mul_zero]
  refine (hI.const_mul c).congr (Eventually.of_forall fun y => ?_)
  change c*(g y*ρ y) = c*ρ y*G y
  rw [← he,← mul_assoc]

theorem stringGreenSlope_integral_left (z a b : ℝ) (hab : a ≤ b) (hb : b ≤ z) :
    (∫ y in a..b, stringGreenDoubleDerivative m hm hc z y) =
      stringExpGreenLeftSlope m hm hc z b-stringExpGreenLeftSlope m hm hc z a := by
  let L := stringExpGreenLeftSlope m hm hc z
  let c := coupling m*varpi m hm
  have hAC : AbsolutelyContinuousOnInterval L a b :=
    ((stringExpSolution_ode m hm hc 1 (by norm_num)).2.2 a b).const_mul _
  rw [← hAC.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae_restrict
  have hAE := (Measure.restrict_le_self (μ := volume) (s := uIoc a b)).absolutelyContinuous.ae_le
    (stringExpSolution_ode m hm hc 1 (by norm_num)).2.1
  filter_upwards [hAE,ae_restrict_mem measurableSet_uIoc] with y hy hyI
  rw [uIoc_of_le hab] at hyI
  have hyz := hyI.2.trans hb
  have hD : HasDerivAt L ((stringExpSolution m hm hc (-1) z/2)*
      (c*stringDensity m hm hc y*stringExpSolution m hm hc 1 y)) y := hy.const_mul _
  rw [hD.deriv,stringGreenDoubleDerivative,stringExpGreen,min_eq_left hyz,max_eq_right hyz]
  ring

theorem stringGreenSlope_integral_right (z a b : ℝ) (hab : a ≤ b) (ha : z ≤ a) :
    (∫ y in a..b, stringGreenDoubleDerivative m hm hc z y) =
      stringExpGreenRightSlope m hm hc z b-stringExpGreenRightSlope m hm hc z a := by
  let R := stringExpGreenRightSlope m hm hc z
  let c := coupling m*varpi m hm
  have hAC : AbsolutelyContinuousOnInterval R a b :=
    ((stringExpSolution_ode m hm hc (-1) (by norm_num)).2.2 a b).const_mul _
  rw [← hAC.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae_restrict
  have hAE := (Measure.restrict_le_self (μ := volume) (s := uIoc a b)).absolutelyContinuous.ae_le
    (stringExpSolution_ode m hm hc (-1) (by norm_num)).2.1
  filter_upwards [hAE,ae_restrict_mem measurableSet_uIoc] with y hy hyI
  rw [uIoc_of_le hab] at hyI
  have hzy := ha.trans hyI.1.le
  have hD : HasDerivAt R ((stringExpSolution m hm hc 1 z/2)*
      (c*stringDensity m hm hc y*stringExpSolution m hm hc (-1) y)) y := hy.const_mul _
  rw [hD.deriv,stringGreenDoubleDerivative,stringExpGreen,min_eq_right hzy,max_eq_left hzy]
  ring

theorem stringGreenSlope_cumulative (z : ℝ) :
    (∀ y : ℝ, stringExpGreenSlope m hm hc z y =
      (∫ x in Iic y, stringGreenDoubleDerivative m hm hc z x)-(if z<y then 1 else 0)) ∧
    (∫ x, stringGreenDoubleDerivative m hm hc z x) = 1 := by
  let V := stringGreenDoubleDerivative m hm hc z
  let L := stringExpGreenLeftSlope m hm hc z
  let R := stringExpGreenRightSlope m hm hc z
  let D := stringExpGreenSlope m hm hc z
  let I (y : ℝ) := ∫ x in Iic y, V x
  have hV := stringGreenDoubleDerivative_integrable m hm hc z
  obtain ⟨A,B,hA,hB,hL,hR⟩ := stringExpGreen_free_ends m hm hc z
  have hI₀ (y : ℝ) (hy : y ≤ A) : I y = 0 := by
    change (∫ x in Iic y, V x) = 0
    have he : V =ᵐ[volume.restrict (Iic y)] (fun _ => 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      unfold V stringGreenDoubleDerivative
      rw [(hL x (hx.trans hy)).1,mul_zero,zero_mul]
    rw [integral_congr_ae he,integral_zero]
  have hi (a b : ℝ) : I b-I a = ∫ x in a..b, V x := by
    have h := intervalIntegral.integral_Iio_sub_Iio' (a := a) (b := b)
      hV.integrableOn hV.integrableOn
    rw [← integral_Iic_eq_integral_Iio,← integral_Iic_eq_integral_Iio] at h
    exact h
  have hDa : L A = 0 := by
    have h := (hL A le_rfl).2
    rw [stringExpGreenSlope,ite_eq_left hA.le] at h
    exact h
  have hL' (y : ℝ) (hy : y ≤ z) : D y = I y := by
    rcases le_total y A with h | h
    · exact (hL y h).2.trans (hI₀ y h).symm
    · have H := hi A y
      rw [hI₀ A le_rfl,sub_zero,stringGreenSlope_integral_left m hm hc z A y h hy] at H
      change I y = L y-L A at H
      rw [hDa,sub_zero] at H
      unfold D stringExpGreenSlope
      rw [ite_eq_left hy]
      exact H.symm
  have hForm (y : ℝ) : D y = I y-(if z<y then 1 else 0) := by
    by_cases hy : z<y
    · have h := hi z y
      rw [stringGreenSlope_integral_right m hm hc z z y hy.le le_rfl] at h
      change I y-I z = R y-R z at h
      have hz := hL' z le_rfl
      change (if z ≤ z then L z else R z) = I z at hz
      rw [ite_eq_left le_rfl] at hz
      have hJump := stringExpGreenSlope_jump m hm hc z
      change R z-L z = -1 at hJump
      unfold D stringExpGreenSlope
      rw [ite_eq_right hy.not_ge,ite_eq_left hy]
      linarith only [h,hz,hJump]
    · rw [ite_eq_right hy,sub_zero]
      exact hL' y (le_of_not_gt hy)
  refine ⟨hForm,?_⟩
  have h := hForm B
  rw [ite_eq_left hB] at h
  have hDB : D B = 0 := (hR B le_rfl).2
  rw [hDB] at h
  have hr : (∫ x in (Iic B)ᶜ, V x) = 0 := by
    have he : V =ᵐ[volume.restrict (Iic B)ᶜ] (fun _ => 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Iic.compl] with x hx
      have hx' : B < x := lt_of_not_ge hx
      unfold V stringGreenDoubleDerivative
      rw [(hR x hx'.le).1,mul_zero,zero_mul]
    rw [integral_congr_ae he,integral_zero]
  have hsum := integral_add_compl (s := Iic B) measurableSet_Iic hV
  rw [hr,add_zero] at hsum
  change I B = ∫ x, V x at hsum
  rw [← hsum]
  linarith only [h]

end
end PersymmetricExtremals.Chains.StringMeasure
