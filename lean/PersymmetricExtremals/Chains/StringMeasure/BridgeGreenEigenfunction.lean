import PersymmetricExtremals.Chains.StringMeasure.StringBridgeReduction
import PersymmetricExtremals.Chains.StringMeasure.ProbabilityGreenPrimitive

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory Filter InnerProductSpace Set
open scoped InnerProductSpace ENNReal

noncomputable section

private theorem bridgeKernel_abs_le_one (s t : UnitPoint) : |bridgeKernel s t| ≤ 1 := by
  rw [← bridgeRepresenter_inner s t,← Real.norm_eq_abs]
  simpa only [bridgeRepresenter_norm,one_mul] using
    norm_inner_le_norm (𝕜 := ℝ) (bridgeRepresenter s) (bridgeRepresenter t)

private theorem bridge_integral_continuous (θ : Measure UnitPoint) [IsProbabilityMeasure θ]
    (ψ : BridgeL2 θ) :
    Continuous (fun s : UnitPoint => ∫ t : UnitPoint, bridgeKernel s t*ψ t ∂θ) := by
  have hψ : Integrable (ψ : UnitPoint → ℝ) θ := (Lp.memLp ψ).integrable (by norm_num)
  apply continuous_of_dominated (bound := fun t => ‖ψ t‖)
  · intro s
    have hC : Continuous (fun t : UnitPoint => bridgeKernel s t) := by
      simpa only [bridgeKernel, min_comm (s:ℝ), mul_comm (s:ℝ), mul_comm (bridgeWeight s)] using
        bridgeKernel_continuous s
    exact hC.aestronglyMeasurable.mul hψ.aestronglyMeasurable
  · intro s
    exact Eventually.of_forall fun t => by
      rw [norm_mul,Real.norm_eq_abs (bridgeKernel s t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (bridgeKernel_abs_le_one s t)
  · exact hψ.norm
  · exact Eventually.of_forall fun t => (bridgeKernel_continuous t).mul continuous_const

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

/-- A nonzero bridge level has an eigenfunction representative satisfying
the Stieltjes Green equation pointwise, with zero endpoint values. -/
theorem bridge_probability_Green {l : ℝ} (hl : l ≠ 0)
    {ψ : BridgeL2 (stringThetaUnit m hm hc)}
    (hψ : bridgeIntegralOperator (stringThetaUnit m hm hc) ψ = l • ψ) :
    let ν := quantileMeasure (stringMeasure m hm hc)
    let τ := 1/(l*halfMeanDistance m hm hc)
    ∃ a : ℝ → ℝ, Measurable a ∧ Integrable a ν ∧ a 0 = 0 ∧ a 1 = 0 ∧
      (ψ =ᵐ[stringThetaUnit m hm hc] fun t => a t / bridgeWeight t) ∧
      (∀ p ∈ Icc (0:ℝ) 1, a p = τ*∫ t, (min p t-p*t)*a t ∂ν) ∧
      (∀ s : UnitPoint, a s = l⁻¹*bridgeWeight s*
        ∫ t : UnitPoint, bridgeKernel s t*ψ t ∂stringThetaUnit m hm hc) := by
  classical
  let θ := stringThetaUnit m hm hc
  let ν := quantileMeasure (stringMeasure m hm hc)
  let b := halfMeanDistance m hm hc
  let τ := 1/(l*b)
  let := stringQuantileMeasure_finite m hm hc
  have hb := string_halfMeanDistance_pos m hm hc
  let I (s : UnitPoint) := ∫ t : UnitPoint, bridgeKernel s t*ψ t ∂θ
  let v (s : UnitPoint) := l⁻¹*I s
  have hvC : Continuous v := continuous_const.mul (bridge_integral_continuous θ ψ)
  have hv : ψ =ᵐ[θ] v := by
    filter_upwards [bridgeIntegralOperator_ae θ ψ,Lp.coeFn_smul l ψ] with s hs hs'
    change ψ s = l⁻¹*I s
    change bridgeIntegralOperator θ ψ s = I s at hs
    have he : bridgeIntegralOperator θ ψ = l • ψ := hψ
    rw [← hs,he,hs']
    change ψ s = l⁻¹*(l*ψ s)
    rw [← mul_assoc,inv_mul_cancel₀ hl,one_mul]
  let a (p : ℝ) := if h : p ∈ Ioo (0:ℝ) 1 then bridgeWeight p*v ⟨p,h⟩ else 0
  have haM : Measurable a := by
    unfold a
    exact Measurable.dite (f := fun s : UnitPoint => bridgeWeight s*v s) (g := fun _ => 0)
      ((by unfold bridgeWeight; fun_prop : Continuous (fun s : UnitPoint => bridgeWeight s)).mul hvC).measurable
      measurable_const measurableSet_Ioo
  have ha0 : a 0 = 0 := dite_eq_right (by simp)
  have ha1 : a 1 = 0 := dite_eq_right (by simp)
  have hva (s : UnitPoint) : a s/bridgeWeight s = v s := by
    rw [show a s = bridgeWeight s*v s from dite_eq_left s.property]
    exact mul_div_cancel_left₀ _ (bridgeWeight_pos s.property).ne'
  have hθp (s : UnitPoint) : I s =
      ∫ t : UnitPoint, bridgeKernel s t*(a t/bridgeWeight t) ∂θ := by
    apply integral_congr_ae
    filter_upwards [hv] with t ht
    rw [ht, hva]
  have hν : ∀ᵐ p ∂ν, p ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hψI : Integrable (ψ : UnitPoint → ℝ) θ := (Lp.memLp ψ).integrable (by norm_num)
  have haI : Integrable a ν := by
    apply memLp_one_iff_integrable.1
    apply MemLp.of_bound haM.aestronglyMeasurable (|l⁻¹| * (∫ t : UnitPoint, ‖ψ t‖ ∂θ))
    filter_upwards [hν] with p hp
    let s : UnitPoint := ⟨p,hp⟩
    have hw := (bridgeWeight_pos hp).le
    have hw₁ : bridgeWeight p ≤ 1 := by
      unfold bridgeWeight
      apply (Real.sqrt_le_iff).2
      exact ⟨zero_le_one,by nlinarith [sq_nonneg (p-1/2)]⟩
    have hi : ‖I s‖ ≤ ∫ t : UnitPoint, ‖ψ t‖ ∂θ := by
      apply (norm_integral_le_integral_norm _).trans
      have hm : Integrable (fun t : UnitPoint => bridgeKernel s t*ψ t) θ := by
        apply hψI.bdd_mul
        · have hC : Continuous (fun t : UnitPoint => bridgeKernel s t) := by
            simpa only [bridgeKernel, min_comm (s:ℝ), mul_comm (s:ℝ), mul_comm (bridgeWeight s)] using
              bridgeKernel_continuous s
          exact hC.aestronglyMeasurable
        · exact Eventually.of_forall (fun t => by rw [Real.norm_eq_abs]; exact bridgeKernel_abs_le_one s t)
      apply integral_mono_ae hm.norm hψI.norm
      exact Eventually.of_forall fun t => by
        change ‖bridgeKernel s t*ψ t‖ ≤ ‖ψ t‖
        rw [norm_mul,Real.norm_eq_abs (bridgeKernel s t)]
        exact mul_le_of_le_one_left (norm_nonneg _) (bridgeKernel_abs_le_one s t)
    rw [show a p = bridgeWeight p*v s from dite_eq_left hp,norm_mul,Real.norm_of_nonneg hw]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw₁).trans (by
      unfold v
      rw [norm_mul,Real.norm_eq_abs l⁻¹]
      exact mul_le_mul_of_nonneg_left hi (abs_nonneg _))
  dsimp only
  refine ⟨a,haM,haI,ha0,ha1,?_ ,?_,?_⟩
  · exact hv.trans (Eventually.of_forall fun s => (hva s).symm)
  · intro p hp
    rcases eq_or_ne p 0 with rfl | h0
    · rw [ha0]
      have he : (fun t => (min 0 t-0*t)*a t) =ᵐ[ν] (fun _ => 0) := by
        filter_upwards [hν] with t ht
        rw [min_eq_left ht.1.le,zero_mul,sub_zero,zero_mul]
      rw [integral_congr_ae he]
      simp
    rcases eq_or_ne p 1 with rfl | h1
    · rw [ha1]
      have he : (fun t => (min 1 t-1*t)*a t) =ᵐ[ν] (fun _ => 0) := by
        filter_upwards [hν] with t ht
        rw [min_eq_right ht.2.le,one_mul,sub_self,zero_mul]
      rw [integral_congr_ae he]
      simp
    let s : UnitPoint := ⟨p,lt_of_le_of_ne hp.1 (Ne.symm h0),lt_of_le_of_ne hp.2 h1⟩
    have hG := stringBridge_integral_of_primitive m hm hc haM s
    rw [← hθp s] at hG
    change b*bridgeWeight p*(I s) = _ at hG
    rw [← hG,show a p = bridgeWeight p*(l⁻¹*I s) from dite_eq_left s.property]
    change bridgeWeight p*(l⁻¹*I s) = (1/(l*b))*(b*bridgeWeight p*I s)
    let v := I s
    change bridgeWeight p*(l⁻¹*v) = (1/(l*b))*(b*bridgeWeight p*v)
    field_simp [hl,show b ≠ 0 from hb.ne']

  · intro s
    rw [show a s = bridgeWeight s*v s from dite_eq_left s.property]
    change bridgeWeight s*(l⁻¹*I s) = l⁻¹*bridgeWeight s*I s
    ring

end
end PersymmetricExtremals.Chains.StringMeasure
