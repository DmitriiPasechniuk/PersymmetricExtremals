import PersymmetricExtremals.Chains.StringMeasure.StringProbabilityGreen
import PersymmetricExtremals.Chains.StringMeasure.StringTheta
import PersymmetricExtremals.Chains.StringMeasure.BridgeOperator

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem string_halfMeanDistance_pos : 0 < halfMeanDistance m hm hc := by
  let := stringQuantileMeasure_finite m hm hc
  rw [← stringWeightedQuantileMass_eq]
  exact ENNReal.toReal_pos (quantileWeight_mass_pos (μ := stringMeasure m hm hc)).ne'
    quantileWeight_mass_finite.ne

/-- Weighting the Stieltjes measure by the square of the bridge weight
converts the Dirichlet kernel to the normalized bridge kernel. -/
theorem stringBridge_integral_of_primitive {a : ℝ → ℝ} (ha : Measurable a) (s : UnitPoint) :
    (halfMeanDistance m hm hc*bridgeWeight s)*
      (∫ t : UnitPoint, bridgeKernel s t*(a t/bridgeWeight t) ∂stringThetaUnit m hm hc) =
      ∫ t, (min (s:ℝ) t-(s:ℝ)*t)*a t ∂quantileMeasure (stringMeasure m hm hc) := by
  let ν := quantileMeasure (stringMeasure m hm hc)
  let θ := stringTheta m hm hc
  let θU := stringThetaUnit m hm hc
  let b := halfMeanDistance m hm hc
  let w := bridgeWeight
  let g (t : ℝ) := bridgeKernel s t*(a t/w t)
  have hb : 0 < b := string_halfMeanDistance_pos m hm hc
  have hg : Measurable g := by
    unfold g w bridgeKernel bridgeWeight
    fun_prop
  have hMap : (∫ t : UnitPoint, g t ∂θU) = ∫ t, g t ∂θ := by
    have hM : θU.map Subtype.val = θ := stringThetaUnit_map m hm hc
    rw [← hM]
    exact (integral_map measurable_subtype_coe.aemeasurable hg.aestronglyMeasurable).symm
  change (b*w s)*(∫ t : UnitPoint, g t ∂θU) = _
  rw [hMap]
  change (b*w s)*(∫ t, g t ∂stringTheta m hm hc) = _
  rw [stringTheta_literal_formula,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hb.le,smul_eq_mul]
  have hW : Measurable (fun t => ENNReal.ofReal (w t^2)) := by
    unfold w bridgeWeight
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hW
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hsc (d : ℝ) : (b*w s)*(b⁻¹*d) = w s*d := by
    calc
      _ = w s*(b*b⁻¹)*d := by ring
      _ = _ := by rw [mul_inv_cancel₀ hb.ne',mul_one]
  rw [hsc,← integral_const_mul]
  apply integral_congr_ae
  have hν : ∀ᵐ t ∂ν, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hν] with t ht
  change w s*((ENNReal.ofReal (w t^2)).toReal • g t) = _
  rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  dsimp only [g,bridgeKernel,w]
  field_simp [(bridgeWeight_pos s.property).ne',(bridgeWeight_pos ht).ne']

theorem freeString_primitive_bound_weight {τ : ℝ} (hτ : τ ≠ 0) {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) {M : ℝ} (hMb : ∀ x, |f x| ≤ M)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    |stringQuantilePrimitive m hm hc f s| ≤ M*min s (1-s) ∧
    M*min s (1-s) ≤ 2*M*bridgeWeight s^2 := by
  refine ⟨freeString_primitive_bound m hm hc hτ hf (Ioo_subset_Icc_self hs) hMb, ?_⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hMb 0)
  have hw₂ : bridgeWeight s^2 = s*(1-s) :=
    Real.sq_sqrt (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))
  rw [hw₂]
  calc
    M*min s (1-s) ≤ M*(2*(s*(1-s))) := by
      apply mul_le_mul_of_nonneg_left _ hM
      rcases le_total s (1-s) with h | h
      · rw [min_eq_left h]
        nlinarith [mul_nonneg hs.1.le (show 0 ≤ 1-2*s by linarith)]
      · rw [min_eq_right h]
        nlinarith [mul_nonneg (sub_nonneg.mpr hs.2.le) (show 0 ≤ 2*s-1 by linarith)]
    _ = _ := by ring

theorem freeString_bridge_eigen_eq {τ : ℝ} (hτ : τ ≠ 0) {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) :
    let θ := stringThetaUnit m hm hc
    ∃ ψ : BridgeL2 θ,
      (ψ =ᵐ[θ] fun s => stringQuantilePrimitive m hm hc f s / bridgeWeight s) ∧
      bridgeIntegralOperator θ ψ = (1/(τ*halfMeanDistance m hm hc)) • ψ := by
  let θ := stringThetaUnit m hm hc
  let b := halfMeanDistance m hm hc
  let a := stringQuantilePrimitive m hm hc f
  let v (s : UnitPoint) := a s / bridgeWeight s
  have hb : 0 < b := string_halfMeanDistance_pos m hm hc
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1 hf.bounded
  have hMb (x : ℝ) : |f x| ≤ M := by
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hM (mem_range_self x)
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hMb 0)
  have hvC : Continuous v := by
    refine ((freeString_primitive_continuous m hm hc hf).comp continuous_subtype_val).div ?_ ?_
    · unfold bridgeWeight
      fun_prop
    · exact fun s => (bridgeWeight_pos s.property).ne'
  have hvB (s : UnitPoint) : ‖v s‖ ≤ 2*M := by
    have hp := s.property
    have hw := bridgeWeight_pos hp
    have hw₂ : bridgeWeight s^2 = (s:ℝ)*(1-s) := by
      exact Real.sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
    have hw₁ : bridgeWeight s ≤ 1 := by
      apply (sq_le_sq₀ hw.le zero_le_one).1
      rw [hw₂]
      nlinarith [sq_nonneg ((s:ℝ)-1/2)]
    rw [Real.norm_eq_abs,show v s = a s/bridgeWeight s from rfl,abs_div,abs_of_pos hw]
    apply (div_le_iff₀ hw).2
    calc
      _ ≤ 2*M*bridgeWeight s^2 := by
        obtain ⟨h₁,h₂⟩ := freeString_primitive_bound_weight m hm hc hτ hf hMb hp
        exact h₁.trans h₂
      _ ≤ 2*M*bridgeWeight s := by
        have h := mul_le_mul_of_nonneg_right hw₁ hw.le
        nlinarith only [mul_le_mul_of_nonneg_left h hM₀]
  have hMem : MemLp v 2 θ := MemLp.of_bound hvC.aestronglyMeasurable _ (Eventually.of_forall hvB)
  let ψ : BridgeL2 θ := hMem.toLp v
  have hrep : ψ =ᵐ[θ] v := hMem.coeFn_toLp
  refine ⟨ψ,hrep,?_⟩
  apply Lp.ext
  filter_upwards [bridgeIntegralOperator_ae θ ψ, hrep, Lp.coeFn_smul (1/(τ*b)) ψ] with s hK hP hS
  change bridgeIntegralOperator θ ψ s = ((1/(τ*b)) • ψ : BridgeL2 θ) s
  rw [hK,hS]
  change (∫ t : UnitPoint, bridgeKernel s t*ψ t ∂θ) = (1/(τ*b))*ψ s
  rw [hP]
  have hI : (∫ t : UnitPoint, bridgeKernel s t*ψ t ∂θ) =
      ∫ t : UnitPoint, bridgeKernel s t*v t ∂θ := by
    apply integral_congr_ae
    filter_upwards [hrep] with t ht
    rw [ht]
  rw [hI]
  have hG := freeString_probability_Green m hm hc hτ hf (Ioo_subset_Icc_self s.property)
  have hC := stringBridge_integral_of_primitive m hm hc
    (freeString_primitive_continuous m hm hc hf).measurable s
  change (b*bridgeWeight s)*(∫ t : UnitPoint, bridgeKernel s t*v t ∂θ) = _ at hC
  rw [← hC] at hG
  change a s = τ*((b*bridgeWeight s)*(∫ t : UnitPoint, bridgeKernel s t*v t ∂θ)) at hG
  let I : ℝ := ∫ t : UnitPoint, bridgeKernel s t*v t ∂θ
  have hw := (bridgeWeight_pos s.property).ne'
  change I = (1/(τ*b))*(a s/bridgeWeight s)
  rw [show (1/(τ*b))*(a s/bridgeWeight s) = a s/(τ*b*bridgeWeight s) by
    field_simp [hτ,hb.ne',hw]]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero hτ hb.ne') hw)).2
  change a s = τ*((b*bridgeWeight s)*I) at hG
  linear_combination -hG

end
end PersymmetricExtremals.Chains.StringMeasure
