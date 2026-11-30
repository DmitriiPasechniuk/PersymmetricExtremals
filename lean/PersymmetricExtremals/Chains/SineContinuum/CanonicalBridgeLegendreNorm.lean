import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeLegendreMode

namespace PersymmetricExtremals.Chains.SineContinuum

open Polynomial StringMeasure MeasureTheory Set Filter Real
open scoped Interval InnerProductSpace

noncomputable section

/-- The weighted derivative norm of the shifted classical Legendre polynomial,
from the Sturm equation and its exact unweighted norm. -/
theorem shiftedLegendre_weighted_derivative_norm (j : ℕ) :
    (∫ s in (0:ℝ)..1, s*(1-s)*((shifted j).derivative.eval (s:ℝ))^2) =
      canonicalBridgeDegree j/(2*(j:ℝ)+1) := by
  let q : Polynomial ℝ := X-X^2
  let P := shifted j
  let E := (q*P.derivative)*P
  let degree := canonicalBridgeDegree j
  have hSturm := eq_neg_of_add_eq_zero_left (shifted_sturm j)
  change (q*P.derivative).derivative = -(C degree*P) at hSturm
  have hE : E.derivative = q*P.derivative^2-C degree*P^2 := by
    unfold E
    rw [derivative_mul,hSturm]
    ring
  have h₀ : E.eval 0 = 0 := by simp [E,q]
  have h₁ : E.eval 1 = 0 := by simp [E,q]
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => E.hasDerivAt x)
    (E.derivative.continuous.intervalIntegrable (μ := volume) 0 1)
  rw [h₀,h₁,sub_self] at hI
  have hfun : (fun s => E.derivative.eval s) =
      fun s => s*(1-s)*(P.derivative.eval s)^2-degree*(P.eval s)^2 := by
    funext s
    rw [hE,eval_sub,eval_mul,eval_mul,eval_C,eval_pow,eval_pow]
    simp only [q,eval_sub,eval_X,eval_pow]
    ring
  have h₁I : IntervalIntegrable (fun s : ℝ => s*(1-s)*(P.derivative.eval s)^2) volume 0 1 :=
    ((continuous_id.mul (continuous_const.sub continuous_id)).mul
      (P.derivative.continuous.pow 2)).intervalIntegrable _ _
  have h₂I : IntervalIntegrable (fun s : ℝ => degree*(P.eval s)^2) volume 0 1 :=
    ((P.continuous.pow 2).const_mul degree).intervalIntegrable _ _
  rw [hfun,intervalIntegral.integral_sub h₁I h₂I,intervalIntegral.integral_const_mul] at hI
  have hN : (∫ s in (0:ℝ)..1, (P.eval s)^2) = 1/(2*(j:ℝ)+1) := by
    have hNorm := legendre_norm j
    change (∫ s in (0:ℝ)..1, (P*P).eval s) = _ at hNorm
    simpa only [eval_mul,pow_two] using hNorm
  rw [hN] at hI
  change (∫ s in (0:ℝ)..1, s*(1-s)*(P.derivative.eval s)^2) = degree/(2*(j:ℝ)+1)
  linear_combination hI

theorem canonicalBridgeLegendreMode_norm {j : ℕ} (hj : 0<j) :
    ‖canonicalBridgeLegendreMode j‖ = 1 := by
  let v := canonicalBridgeLegendreMode j
  let degree := canonicalBridgeDegree j
  let r := canonicalBridgeModeScale j
  have hv : v =ᵐ[canonicalBridgeMeasure] fun s => canonicalBridgeModeValue j s :=
    (canonicalBridgeMode_memLp j).coeFn_toLp
  have hdegree : 0 < degree := canonicalBridgeDegree_pos hj
  have hr : r^2 = (2*(j:ℝ)+1)/degree := by
    unfold r canonicalBridgeModeScale
    exact sq_sqrt (div_nonneg (by positivity) hdegree.le)
  have hM : ‖v‖^2 = ∫ s : UnitPoint, r^2*((s:ℝ)*(1-(s:ℝ))*((shifted j).derivative.eval (s:ℝ))^2)
      ∂canonicalBridgeMeasure := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with p hp
    change ⟪v p,v p⟫_ℝ =
      r^2*((p:ℝ)*(1-(p:ℝ))*((shifted j).derivative.eval (p:ℝ))^2)
    rw [hp,Real.inner_apply]
    change (-r*bridgeWeight p*(shifted j).derivative.eval (p:ℝ))*
      (-r*bridgeWeight p*(shifted j).derivative.eval (p:ℝ)) =
      r^2*((p:ℝ)*(1-(p:ℝ))*((shifted j).derivative.eval (p:ℝ))^2)
    have hw : bridgeWeight p^2 = (p:ℝ)*(1-(p:ℝ)) :=
      sq_sqrt (mul_nonneg p.property.1.le (sub_nonneg.2 p.property.2.le))
    rw [← hw]
    ring
  rw [integral_const_mul] at hM
  have hI : (∫ s : UnitPoint, (s:ℝ)*(1-(s:ℝ))*((shifted j).derivative.eval (s:ℝ))^2 ∂canonicalBridgeMeasure) =
      degree/(2*(j:ℝ)+1) := by
    rw [canonicalBridgeMeasure_integral
      (fun s => s*(1-s)*((shifted j).derivative.eval (s:ℝ))^2)]
    change (∫ s in Ioo (0:ℝ) 1, s*(1-s)*((shifted j).derivative.eval (s:ℝ))^2) = _
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
    exact shiftedLegendre_weighted_derivative_norm j
  rw [hI,hr] at hM
  have hn : 0 < 2*(j:ℝ)+1 := by positivity
  have hsq : ‖v‖^2 = 1 := by
    convert hM using 1
    field_simp [hdegree.ne',hn.ne']
  change ‖v‖ = 1
  nlinarith only [hsq,norm_nonneg v]

end
end PersymmetricExtremals.Chains.SineContinuum
