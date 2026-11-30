import PersymmetricExtremals.Chains.SineContinuum.SpatialCanonicalResolvent
import PersymmetricExtremals.Chains.SineContinuum.LegendreOrthogonality

namespace PersymmetricExtremals.Chains.SineContinuum

open Polynomial StringMeasure MeasureTheory Set
open scoped Interval

noncomputable section

/-- The Dirichlet kernel of the ordinary second derivative on the unit
interval inverts the second derivative of a polynomial with zero endpoints. -/
theorem unitDirichlet_polynomial_green (A : Polynomial ℝ)
    (hA0 : A.eval 0 = 0) (hA1 : A.eval 1 = 0) (p : UnitPoint) :
    (∫ t : UnitPoint, (min (p:ℝ) (t:ℝ)-(p:ℝ)*(t:ℝ)) *
      (-(A.derivative.derivative.eval (t:ℝ))) ∂canonicalBridgeMeasure) = A.eval (p:ℝ) := by
  let s : ℝ := p
  let N := A.derivative.derivative
  let G (t : ℝ) := (min s t-s*t)*(-(N.eval t))
  let L := A-X*A.derivative
  let R := -A-(1-X)*A.derivative
  have hs : s ∈ Ioo (0:ℝ) 1 := p.property
  have hDL : L.derivative = -X*N := by
    unfold L N
    simp only [derivative_sub,derivative_mul,derivative_X]
    ring
  have hDR : R.derivative = -(1-X)*N := by
    unfold R N
    simp only [derivative_sub,derivative_mul,derivative_neg,derivative_one,derivative_X]
    ring
  change (∫ t : UnitPoint, G t ∂canonicalBridgeMeasure) = A.eval s
  rw [canonicalBridgeMeasure_integral G]
  change (∫ t in Ioo (0:ℝ) 1, G t) = _
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
  have hGC : Continuous G :=
    ((continuous_const.min continuous_id).sub (continuous_const.mul continuous_id)).mul N.continuous.neg
  rw [← intervalIntegral.integral_add_adjacent_intervals (hGC.intervalIntegrable 0 s) (hGC.intervalIntegrable s 1)]
  have hL : (∫ t in (0:ℝ)..s, G t) = (1-s)*(L.eval s-L.eval 0) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => L.hasDerivAt t)
      (L.derivative.continuous.intervalIntegrable (μ := volume) 0 s),← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.1.le] at ht
    change (min s t-s*t)*(-(N.eval t)) = (1-s)*L.derivative.eval t
    rw [min_eq_right ht.2,hDL,eval_mul,eval_neg,eval_X]
    ring
  have hR : (∫ t in s..1, G t) = s*(R.eval 1-R.eval s) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => R.hasDerivAt t)
      (R.derivative.continuous.intervalIntegrable (μ := volume) s 1),← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.2.le] at ht
    change (min s t-s*t)*(-(N.eval t)) = s*R.derivative.eval t
    rw [min_eq_left ht.1,hDR,eval_mul,eval_neg,eval_sub,eval_one,eval_X]
    ring
  rw [hL,hR]
  unfold L R
  simp only [eval_sub,eval_mul,eval_X,eval_neg,eval_one,hA0,hA1,zero_mul,
    sub_self,zero_sub,neg_zero]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
