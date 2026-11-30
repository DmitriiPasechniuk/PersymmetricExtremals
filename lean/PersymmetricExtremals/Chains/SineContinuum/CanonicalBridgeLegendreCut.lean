import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeLegendreNorm

namespace PersymmetricExtremals.Chains.SineContinuum

open Polynomial StringMeasure MeasureTheory Set Filter Real
open scoped Interval InnerProductSpace

noncomputable section

private theorem unitCut_polynomial_integral (P : Polynomial ℝ) (p : UnitPoint) :
    (∫ t : UnitPoint, ((t:ℝ)-(if (p:ℝ)<t then 1 else 0))*P.derivative.eval (t:ℝ)
      ∂canonicalBridgeMeasure) =
      P.eval (p:ℝ)-(∫ t in (0:ℝ)..1, P.eval t) := by
  let s : ℝ := p
  let D := P.derivative
  let L := X*P
  let E (t : ℝ) := (t-(if s<t then 1 else 0))*D.eval t
  have hs : s∈Ioo (0:ℝ) 1 := p.property
  have hL : L.derivative = P+X*D := by
    unfold L D
    rw [derivative_mul,derivative_X,one_mul]
  change (∫ t : UnitPoint, E t ∂canonicalBridgeMeasure) = _
  rw [canonicalBridgeMeasure_integral E]
  have hE : E = fun t => t*D.eval t-(Ioi s).indicator (fun x => D.eval x) t := by
    funext t
    unfold E
    by_cases h : s<t
    · rw [ite_eq_left h,indicator_of_mem (show t∈Ioi s from h)]
      ring
    · rw [ite_eq_right h,indicator_of_notMem (show t∉Ioi s from h),sub_zero,sub_zero]
  have hI₁ : Integrable (fun t => t*D.eval t) unitMeasure := by
    have h := ((continuous_id.mul D.continuous).intervalIntegrable
      (μ := volume) (0:ℝ) 1).1
    exact h.mono_set Ioo_subset_Ioc_self
  have hI₂ : Integrable (fun t => D.eval t) unitMeasure :=
    (D.continuous.intervalIntegrable (μ := volume) (0:ℝ) 1).1.mono_set Ioo_subset_Ioc_self
  rw [hE,integral_sub hI₁ (hI₂.indicator measurableSet_Ioi),integral_indicator measurableSet_Ioi]
  have hFirst : (∫ t, t*D.eval t ∂unitMeasure) =
      P.eval 1-(∫ t in (0:ℝ)..1, P.eval t) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => L.hasDerivAt t)
      (L.derivative.continuous.intervalIntegrable (μ := volume) 0 1)
    simp only [hL,eval_add,eval_mul,eval_X,L,zero_mul,one_mul,sub_zero] at h
    have hA : IntervalIntegrable (fun t : ℝ => t*D.eval t) volume 0 1 :=
      (continuous_id.mul D.continuous).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (P.continuous.intervalIntegrable _ _) hA] at h
    rw [unitMeasure,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
    linarith only [h]
  have hSecond : (∫ t in Ioi s, D.eval t ∂unitMeasure) = P.eval 1-P.eval s := by
    have hSet : Ioi s ∩ Ioo (0:ℝ) 1 = Ioo s 1 := by
      ext t
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.1.trans h.1,h.2⟩⟩
    rw [unitMeasure,Measure.restrict_restrict measurableSet_Ioi,hSet,
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hs.2.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => P.hasDerivAt t) (D.continuous.intervalIntegrable _ _)
  rw [hFirst,hSecond]
  change P.eval 1-(∫ t in (0:ℝ)..1, P.eval t)-(P.eval 1-P.eval s) =
    P.eval s-(∫ t in (0:ℝ)..1, P.eval t)
  ring

/-- The cut coefficients in the normalized derivative modes. -/
theorem canonicalBridge_cut_legendre_coefficient {j : ℕ} (hj : 0<j) (p : UnitPoint) :
    ⟪bridgeCut canonicalBridgeMeasure p,canonicalBridgeLegendreMode j⟫_ℝ =
      -canonicalBridgeModeScale j*legendre j (1-2*(p:ℝ)) := by
  let θ := canonicalBridgeMeasure
  let P := shifted j
  let r := canonicalBridgeModeScale j
  let s : ℝ := p
  have hMean : (∫ t in (0:ℝ)..1, P.eval t) = 0 := by
    have h := legendre_orthogonal (n := j) (j := 0) hj.ne'
    have h₀ (t : ℝ) : legendreValue 0 t = 1 := by
      simp [legendreValue,shifted,shiftedLegendre]
    simp_rw [h₀,mul_one] at h
    exact h
  rw [L2.inner_def]
  have hEq : (∫ a : UnitPoint, ⟪bridgeCut θ p a,canonicalBridgeLegendreMode j a⟫_ℝ ∂θ) =
      ∫ t : UnitPoint, (-r)*(((t:ℝ)-(if s<t then 1 else 0))*P.derivative.eval (t:ℝ)) ∂θ := by
    apply integral_congr_ae
    filter_upwards [(bridgeCut_memLp θ p).coeFn_toLp,(canonicalBridgeMode_memLp j).coeFn_toLp]
      with t hu hv
    change bridgeCut θ p t = bridgeTest s t at hu
    change canonicalBridgeLegendreMode j t = canonicalBridgeModeValue j t at hv
    rw [hu,hv,Real.inner_apply]
    simp only [bridgeTest,indicator_apply,mem_Iio]
    change (((t:ℝ)-(if s<t then 1 else 0))/bridgeWeight t)*
      (-r*bridgeWeight t*P.derivative.eval (t:ℝ)) =
      (-r)*(((t:ℝ)-(if s<t then 1 else 0))*P.derivative.eval (t:ℝ))
    field_simp [(bridgeWeight_pos t.property).ne']
  rw [hEq,integral_const_mul,unitCut_polynomial_integral P p,hMean,sub_zero]
  unfold legendre
  rw [show (1-(1-2*(p:ℝ)))/2 = (p:ℝ) by ring]

end
end PersymmetricExtremals.Chains.SineContinuum
