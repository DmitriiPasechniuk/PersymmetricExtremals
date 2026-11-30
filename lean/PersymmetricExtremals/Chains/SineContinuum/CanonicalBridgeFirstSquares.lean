import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeLegendreMode

namespace PersymmetricExtremals.Chains.SineContinuum

open Polynomial StringMeasure Real

noncomputable section

private theorem shifted_one_polynomial : shifted 1 = 1-2*X := by
  norm_num [shifted,shiftedLegendre,Finset.sum_range_succ,Nat.choose]
  ring

private theorem shifted_two_polynomial : shifted 2 = 1-6*X+6*X^2 := by
  norm_num [shifted,shiftedLegendre,Finset.sum_range_succ,Nat.choose]
  ring

/-- The first two canonical squared mode profiles used by the gap estimate. -/
theorem canonicalBridge_first_two_squares (s : UnitPoint) :
    (canonicalBridgeModeValue 1 s)^2 = 6*(bridgeWeight s)^2 ∧
    (canonicalBridgeModeValue 2 s)^2 = 30*(bridgeWeight s)^2*(1-4*(bridgeWeight s)^2) := by
  let w := bridgeWeight s
  have hw : w^2 = (s:ℝ)*(1-(s:ℝ)) :=
    sq_sqrt (mul_nonneg s.property.1.le (sub_nonneg.2 s.property.2.le))
  have h₁ : (shifted 1).derivative.eval (s:ℝ) = -2 := by
    rw [shifted_one_polynomial]
    simp
  have h₂ : (shifted 2).derivative.eval (s:ℝ) = -6+12*(s:ℝ) := by
    rw [shifted_two_polynomial]
    simp [derivative_mul,derivative_add,derivative_sub]
    ring
  have hr₁ : (canonicalBridgeModeScale 1)^2 = 3/2 := by
    unfold canonicalBridgeModeScale
    rw [Real.sq_sqrt (by norm_num [canonicalBridgeDegree])]
    norm_num [canonicalBridgeDegree]
  have hr₂ : (canonicalBridgeModeScale 2)^2 = 5/6 := by
    unfold canonicalBridgeModeScale
    rw [Real.sq_sqrt (by norm_num [canonicalBridgeDegree])]
    norm_num [canonicalBridgeDegree]
  constructor
  · change (-canonicalBridgeModeScale 1*w*((shifted 1).derivative.eval (s:ℝ)))^2 = 6*w^2
    rw [h₁,mul_pow,mul_pow,neg_sq,hr₁]
    ring
  · change (-canonicalBridgeModeScale 2*w*((shifted 2).derivative.eval (s:ℝ)))^2 =
      30*w^2*(1-4*w^2)
    rw [h₂,mul_pow,mul_pow,neg_sq,hr₂,hw]
    ring

end
end PersymmetricExtremals.Chains.SineContinuum
