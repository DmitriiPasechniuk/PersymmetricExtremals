import PersymmetricExtremals.Chains.SineContinuum.SpatialCanonicalResolvent

namespace PersymmetricExtremals.Chains.SineContinuum

open StringMeasure MeasureTheory Filter Set Real
open scoped Interval InnerProductSpace

noncomputable section

private theorem unitDirichlet_integral (p : UnitPoint) :
    (∫ t : UnitPoint, (min (p:ℝ) (t:ℝ)-(p:ℝ)*(t:ℝ)) ∂canonicalBridgeMeasure) =
      (p:ℝ)*(1-(p:ℝ))/2 := by
  let s : ℝ := p
  let G (x : ℝ) := min s x-s*x
  have hs : s∈Ioo (0:ℝ) 1 := p.property
  change (∫ t : UnitPoint, G t ∂canonicalBridgeMeasure) = s*(1-s)/2
  rw [canonicalBridgeMeasure_integral G]
  change (∫ t in Ioo (0:ℝ) 1, G t) = _
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
  have hGC : Continuous G := (continuous_const.min continuous_id).sub (continuous_const.mul continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hGC.intervalIntegrable 0 s) (hGC.intervalIntegrable s 1)]
  have hL : (∫ t in (0:ℝ)..s, G t) = ∫ t in (0:ℝ)..s, (1-s)*t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.1.le] at ht
    unfold G
    rw [min_eq_right ht.2]
    ring
  have hR : (∫ t in s..1, G t) = ∫ t in s..1, s*(1-t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.2.le] at ht
    unfold G
    rw [min_eq_left ht.1]
    ring
  have hD₁ (t : ℝ) : HasDerivAt (fun x => (1-s)*x^2/2) ((1-s)*t) t := by
    have h := (((hasDerivAt_id t).pow 2).const_mul (1-s)).div_const 2
    change HasDerivAt (fun x => (1-s)*x^2/2) ((1-s)*(2*t^1*1)/2) t at h
    exact h.congr_deriv (by ring)
  have hD₂ (t : ℝ) : HasDerivAt (fun x => s*(x-x^2/2)) (s*(1-t)) t := by
    have h := ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)).const_mul s
    change HasDerivAt (fun x => s*(x-x^2/2)) (s*(1-2*t^1*1/2)) t at h
    exact h.congr_deriv (by ring)
  have hI₁ : IntervalIntegrable (fun t : ℝ => (1-s)*t) volume 0 s :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hI₂ : IntervalIntegrable (fun t : ℝ => s*(1-t)) volume s 1 :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [hL,hR,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ => hD₁ _) hI₁,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ => hD₂ _) hI₂]
  ring

theorem canonicalBridgeWeight_memLp :
    MemLp (fun p : UnitPoint => bridgeWeight p) 2 canonicalBridgeMeasure := by
  have hC : Continuous (fun p : UnitPoint => bridgeWeight p) := by unfold bridgeWeight; fun_prop
  refine MemLp.of_bound hC.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (bridgeWeight_pos p.property).le]
  unfold bridgeWeight
  apply (sqrt_le_iff).2
  exact ⟨zero_le_one,by nlinarith [sq_nonneg ((p:ℝ)-1/2)]⟩

/-- The positive first candidate mode in the bridge space, represented by `w`. -/
def canonicalBridgeWeightMode : BridgeL2 canonicalBridgeMeasure :=
  canonicalBridgeWeight_memLp.toLp _

theorem canonicalBridgeWeightMode_ne_zero : canonicalBridgeWeightMode ≠ 0 := by
  intro h
  have hr := canonicalBridgeWeight_memLp.coeFn_toLp
  change canonicalBridgeWeightMode =ᵐ[canonicalBridgeMeasure] fun p => bridgeWeight p at hr
  rw [h] at hr
  have h0 : ∀ᵐ p ∂canonicalBridgeMeasure, False := by
    filter_upwards [hr,Lp.coeFn_zero (α := UnitPoint) (E := ℝ) (p := 2) (μ := canonicalBridgeMeasure)]
      with p hp hz
    exact (bridgeWeight_pos p.property).ne' (hp.symm.trans hz)
  obtain ⟨_,hFalse⟩ := h0.exists
  exact hFalse

theorem canonicalBridgeWeightMode_eigen :
    bridgeIntegralOperator canonicalBridgeMeasure canonicalBridgeWeightMode =
      (1/2:ℝ) • canonicalBridgeWeightMode := by
  let θ := canonicalBridgeMeasure
  let w := canonicalBridgeWeightMode
  have hw : w =ᵐ[θ] fun p => bridgeWeight p := canonicalBridgeWeight_memLp.coeFn_toLp
  apply Lp.ext
  filter_upwards [bridgeIntegralOperator_ae θ w,Lp.coeFn_smul (1/2:ℝ) w,hw] with s hsI hsS hsW
  rw [hsI,hsS]
  change (∫ t : UnitPoint, bridgeKernel s t*w t ∂θ) = (1/2:ℝ)*w s
  have hI : (∫ t : UnitPoint, bridgeKernel s t*w t ∂θ) =
      (∫ t : UnitPoint, (min (s:ℝ) (t:ℝ)-(s:ℝ)*(t:ℝ))/bridgeWeight s ∂θ) := by
    apply integral_congr_ae
    filter_upwards [hw] with t ht
    rw [ht,bridgeKernel]
    field_simp [(bridgeWeight_pos s.property).ne',(bridgeWeight_pos t.property).ne']
  rw [hI,integral_div,unitDirichlet_integral,hsW]
  have hW : bridgeWeight s^2 = (s:ℝ)*(1-(s:ℝ)) :=
    sq_sqrt (mul_nonneg s.property.1.le (sub_nonneg.2 s.property.2.le))
  rw [← hW]
  field_simp [(bridgeWeight_pos s.property).ne']

/-- Schur's weight for the canonical kernel, in the direction from `p` to `q`. -/
def canonicalBridgeSchurWeight (p q : UnitPoint) : ℝ :=
  (min (p:ℝ) (q:ℝ)-(p:ℝ)*(q:ℝ))/((p:ℝ)*(1-(p:ℝ)))

theorem canonicalBridgeSchurWeight_integral (p : UnitPoint) :
    (∫ q, canonicalBridgeSchurWeight p q ∂canonicalBridgeMeasure) = 1/2 := by
  unfold canonicalBridgeSchurWeight
  rw [integral_div,unitDirichlet_integral]
  field_simp [p.property.1.ne', (sub_pos.2 p.property.2).ne']

end
end PersymmetricExtremals.Chains.SineContinuum
