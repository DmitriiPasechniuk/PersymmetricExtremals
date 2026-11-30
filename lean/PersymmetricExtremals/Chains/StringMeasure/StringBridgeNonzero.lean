import PersymmetricExtremals.Chains.StringMeasure.StringBridgeReduction

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem freeString_bridge_nonzero {τ : ℝ} (hτ : τ ≠ 0) {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) (hfn : f ≠ 0)
    {ψ : BridgeL2 (stringThetaUnit m hm hc)}
    (hrep : ψ =ᵐ[stringThetaUnit m hm hc]
      fun s => stringQuantilePrimitive m hm hc f s / bridgeWeight s) : ψ ≠ 0 := by
  intro hz
  let θU := stringThetaUnit m hm hc
  let θ := stringTheta m hm hc
  let ν := quantileMeasure (stringMeasure m hm hc)
  let a := stringQuantilePrimitive m hm hc f
  rw [hz] at hrep
  have haU : ∀ᵐ (s : UnitPoint) ∂θU, a s = 0 := by
    filter_upwards [hrep,Lp.coeFn_zero ℝ 2 θU] with s hs h0
    have hquot : a s / bridgeWeight s = 0 := hs.symm.trans h0
    exact (div_eq_zero_iff.1 hquot).resolve_right (bridgeWeight_pos s.property).ne'
  have haθ : ∀ᵐ s ∂θ, a s = 0 := by
    change ∀ᵐ s ∂stringTheta m hm hc, a s = 0
    rw [← stringThetaUnit_map]
    exact (ae_map_iff measurable_subtype_coe.aemeasurable
      (measurableSet_eq_fun (freeString_primitive_continuous m hm hc hf).measurable
        measurable_const)).2 haU
  have haν : ∀ᵐ s ∂ν, a s = 0 := by
    change ∀ᵐ s ∂stringTheta m hm hc, a s = 0 at haθ
    rw [stringTheta_literal_formula,Measure.ae_ennreal_smul_measure_iff
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at haθ
    have hW : Measurable (fun t => ENNReal.ofReal (bridgeWeight t^2)) := by
      unfold bridgeWeight
      fun_prop
    have h := (ae_withDensity_iff hW).1 haθ
    have hν : ∀ᵐ s ∂ν, s ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    filter_upwards [h,hν] with s hs hsp
    exact hs (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (bridgeWeight_pos hsp))).ne'
  have ha0 (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) : a p = 0 := by
    rw [show a p = τ * ∫ t, (min p t-p*t)*a t ∂ν from
      freeString_probability_Green m hm hc hτ hf hp]
    have h : (fun t => (min p t-p*t)*a t) =ᵐ[ν] 0 := by
      filter_upwards [haν] with t ht
      simp [ht]
    rw [integral_congr_ae h]
    simp
  have hD (y : ℝ) : deriv f y = 0 := by
    have hF : cdf (stringMeasure m hm hc) y ∈ Icc (0:ℝ) 1 :=
      ⟨cdf_nonneg _ _,cdf_le_one _ _⟩
    rw [freeString_derivative_cumulative m hm hc hf]
    change -τ*a (cdf (stringMeasure m hm hc) y) = 0
    rw [ha0 _ hF,mul_zero]
  have hF (y : ℝ) : f y = f 0 := by
    have h0 (x : ℝ) : HasDerivAt f 0 x := by
      simpa only [hD] using (hf.differentiable x).hasDerivAt
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := y)
      (fun x _ => h0 x) (intervalIntegrable_const (c := (0:ℝ)))
    rw [intervalIntegral.integral_zero,eq_comm,sub_eq_zero] at h
    exact h
  have hc0 : f 0 = 0 := by
    have h := freeString_primitive_one m hm hc hτ hf
    rw [stringQuantilePrimitive_at_one] at h
    simp_rw [hF] at h
    rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
    exact h
  exact hfn (funext fun y => (hF y).trans hc0)

end
end PersymmetricExtremals.Chains.StringMeasure
