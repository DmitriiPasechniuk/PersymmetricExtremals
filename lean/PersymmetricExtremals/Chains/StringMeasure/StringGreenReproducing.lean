import PersymmetricExtremals.Chains.StringMeasure.StringGreenSlopeIntegral

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory Filter Set
open scoped Interval

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

/-- The bilinear form for the free string with the positive potential. -/
def stringFreeForm (f g : ℝ → ℝ) : ℝ :=
  ∫ x, deriv f x*deriv g x+
    coupling m*varpi m hm*stringDensity m hm hc x*f x*g x

/-- The exponential Green function reproduces evaluation for the
free-end string form. The entire boundary contribution is the jump at
the source. -/
theorem stringExpGreen_reproduces (z : ℝ) {f : ℝ → ℝ}
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) :
    stringFreeForm m hm hc f (fun y => stringExpGreen m hm hc y z) = f z := by
  let G (y : ℝ) := stringExpGreen m hm hc y z
  let D := stringExpGreenSlope m hm hc z
  let L := stringExpGreenLeftSlope m hm hc z
  let R := stringExpGreenRightSlope m hm hc z
  let V := stringGreenDoubleDerivative m hm hc z
  let W (y : ℝ) := deriv f y*D y+f y*V y
  let c := coupling m*varpi m hm
  have hG : stringFreeForm m hm hc f G = ∫ y, W y := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume z] with y hy
    have he : deriv G y = D y := (stringExpGreen_derivative m hm hc z hy).deriv
    change deriv f y*deriv G y+c*stringDensity m hm hc y*f y*G y = _
    rw [he]
    change deriv f y*D y+c*stringDensity m hm hc y*f y*G y =
      deriv f y*D y+f y*(c*stringDensity m hm hc y*G y)
    ring
  obtain ⟨A,B,hA,hB,hL,hR⟩ := stringExpGreen_free_ends m hm hc z
  have hWhole : (∫ y, W y) = ∫ y in A..B, W y := by
    rw [intervalIntegral.integral_of_le (hA.trans hB).le,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ Ioc A B
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      have hz : y ≤ A ∨ B < y := by
        simp only [mem_Ioc,not_and_or,not_lt,not_le] at hy
        exact hy
      rcases hz with hl | hr
      · change deriv f y*D y+f y*(c*stringDensity m hm hc y*G y) = 0
        rw [(hL y hl).1,show D y = 0 from (hL y hl).2]
        ring
      · change deriv f y*D y+f y*(c*stringDensity m hm hc y*G y) = 0
        rw [(hR y hr.le).1,show D y = 0 from (hR y hr.le).2]
        ring
  have hLAC : AbsolutelyContinuousOnInterval L A z :=
    ((stringExpSolution_ode m hm hc 1 (by norm_num)).2.2 A z).const_mul _
  have hRAC : AbsolutelyContinuousOnInterval R z B :=
    ((stringExpSolution_ode m hm hc (-1) (by norm_num)).2.2 z B).const_mul _
  have hlEq : W =ᵐ[volume.restrict (uIoc A z)] fun y => deriv f y*L y+f y*deriv L y := by
    have hAE := (Measure.restrict_le_self (μ := volume) (s := uIoc A z)).absolutelyContinuous.ae_le
      (stringExpSolution_ode m hm hc 1 (by norm_num)).2.1
    filter_upwards [hAE,ae_restrict_mem measurableSet_uIoc] with y hy hyI
    rw [uIoc_of_le hA.le] at hyI
    have hD : D y = L y := ite_eq_left hyI.2
    have hd : HasDerivAt L ((stringExpSolution m hm hc (-1) z/2)*
        (c*stringDensity m hm hc y*stringExpSolution m hm hc 1 y)) y := hy.const_mul _
    have hV : deriv L y = V y := by
      change deriv L y = c*stringDensity m hm hc y*stringExpGreen m hm hc y z
      rw [hd.deriv,stringExpGreen,min_eq_left hyI.2,max_eq_right hyI.2]
      ring
    change deriv f y*D y+f y*V y = deriv f y*L y+f y*deriv L y
    rw [hD,hV]
  have hrEq : W =ᵐ[volume.restrict (uIoc z B)] fun y => deriv f y*R y+f y*deriv R y := by
    have hAE := (Measure.restrict_le_self (μ := volume) (s := uIoc z B)).absolutelyContinuous.ae_le
      (stringExpSolution_ode m hm hc (-1) (by norm_num)).2.1
    filter_upwards [hAE,ae_restrict_mem measurableSet_uIoc] with y hy hyI
    rw [uIoc_of_le hB.le] at hyI
    have hD : D y = R y := ite_eq_right hyI.1.not_ge
    have hd : HasDerivAt R ((stringExpSolution m hm hc 1 z/2)*
        (c*stringDensity m hm hc y*stringExpSolution m hm hc (-1) y)) y := hy.const_mul _
    have hV : deriv R y = V y := by
      change deriv R y = c*stringDensity m hm hc y*stringExpGreen m hm hc y z
      rw [hd.deriv,stringExpGreen,min_eq_right hyI.1.le,max_eq_left hyI.1.le]
      ring
    change deriv f y*D y+f y*V y = deriv f y*R y+f y*deriv R y
    rw [hD,hV]
  have hlI : IntervalIntegrable W volume A z :=
    (((hf A z).intervalIntegrable_deriv.mul_continuousOn hLAC.continuousOn).add
      (hLAC.intervalIntegrable_deriv.continuousOn_mul (hf A z).continuousOn)).congr_ae hlEq.symm
  have hrI : IntervalIntegrable W volume z B :=
    (((hf z B).intervalIntegrable_deriv.mul_continuousOn hRAC.continuousOn).add
      (hRAC.intervalIntegrable_deriv.continuousOn_mul (hf z B).continuousOn)).congr_ae hrEq.symm
  have hLA : L A = 0 := by
    have e : D A = L A := ite_eq_left hA.le
    exact e.symm.trans (hL A le_rfl).2
  have hRB : R B = 0 := by
    have e : D B = R B := ite_eq_right hB.not_ge
    exact e.symm.trans (hR B le_rfl).2
  rw [show stringFreeForm m hm hc f (fun y => stringExpGreen m hm hc y z) = ∫ y, W y from hG,
    hWhole,← intervalIntegral.integral_add_adjacent_intervals hlI hrI,
    intervalIntegral.integral_congr_ae_restrict hlEq,intervalIntegral.integral_congr_ae_restrict hrEq,
    (hf A z).integral_deriv_mul_eq_sub hLAC,(hf z B).integral_deriv_mul_eq_sub hRAC,hLA,hRB]
  have hj := stringExpGreenSlope_jump m hm hc z
  change R z-L z = -1 at hj
  linear_combination -f z*hj

end
end PersymmetricExtremals.Chains.StringMeasure
