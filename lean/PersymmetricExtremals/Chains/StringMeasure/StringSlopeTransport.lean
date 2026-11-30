import PersymmetricExtremals.Chains.StringMeasure.StringMeanZeroRepresentation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval Topology
noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem stringSlope_measurableEmbedding : MeasurableEmbedding (Subtype.val : UnitPoint → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ioo

/-- Extend a slope on the probability interval by zero. -/
def stringSlopeExtend (v : UnitPoint → ℝ) : ℝ → ℝ :=
  Function.extend (Subtype.val : UnitPoint → ℝ) v 0

theorem stringSlopeExtend_apply (v : UnitPoint → ℝ) (p : UnitPoint) :
    stringSlopeExtend v p=v p :=
  Subtype.val_injective.extend_apply _ _ p

theorem stringSlopeExtend_measurable {v : UnitPoint → ℝ} (hv : Measurable v) :
    Measurable (stringSlopeExtend v) :=
  stringSlope_measurableEmbedding.measurable_extend hv measurable_const

theorem stringSlopeExtend_memLp {v : UnitPoint → ℝ} :
    MemLp (stringSlopeExtend v) 2 (stringTheta m hm hc) ↔
      MemLp v 2 (stringThetaUnit m hm hc) := by
  rw [← stringThetaUnit_map, stringSlope_measurableEmbedding.memLp_map_measure_iff]
  simp only [Function.comp_def,stringSlopeExtend_apply]

theorem stringSlope_integrable_sq_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hM : Measurable f) :
    Integrable (fun p => (f p)^2) μ ↔ MemLp f 2 μ := by
  have h := integrable_norm_rpow_iff (μ := μ) hM.aestronglyMeasurable
    (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num : (2:ℝ≥0∞)≠∞)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using h

private theorem stringSlope_measure_weighted (v : ℝ → ℝ) :
    Integrable v (stringTheta m hm hc) ↔
      Integrable (fun p => bridgeWeight p^2*v p) (quantileMeasure (stringMeasure m hm hc)) := by
  let b := halfMeanDistance m hm hc
  let ν := quantileMeasure (stringMeasure m hm hc)
  have hb : 0<b := string_halfMeanDistance_pos m hm hc
  have hb₁ : (ENNReal.ofReal b)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hb₂ : (ENNReal.ofReal b)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hb)
  have hw : Measurable (fun p => ENNReal.ofReal (bridgeWeight p^2)) := by
    unfold bridgeWeight
    fun_prop
  rw [stringTheta_literal_formula,integrable_smul_measure hb₁ hb₂]
  have h := integrable_withDensity_iff_integrable_smul' (μ := ν) (g := v) hw
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul] using h

private theorem stringSlope_zero_ends (p : ℝ) (hp : p=0 ∨ p=1) : bridgeWeight p=0 := by
  rcases hp with rfl | rfl <;> norm_num [bridgeWeight]

private theorem stringSlope_weighted_integrable_volume {v : ℝ → ℝ} (hv : Measurable v) :
    Integrable (fun x => bridgeWeight (cdf (stringMeasure m hm hc) x)^2 *
      v (cdf (stringMeasure m hm hc) x)) ↔ Integrable v (stringTheta m hm hc) := by
  let P := (cdf (stringMeasure m hm hc) : ℝ → ℝ)
  let U := P ⁻¹' Ioo (0:ℝ) 1
  let V (p : ℝ) := bridgeWeight p^2*v p
  have hM : Measurable P := cdf_continuous.measurable
  have hV : Measurable V := by unfold V bridgeWeight; fun_prop
  have hU : MeasurableSet U := hM measurableSet_Ioo
  have hP := (stringQuantile_cdf_pushforwards m hm hc).1
  refine Iff.trans ?_ (stringSlope_measure_weighted m hm hc v).symm
  change Integrable (V ∘ P) ↔ Integrable V (quantileMeasure (stringMeasure m hm hc))
  rw [← hP,integrable_map_measure hV.aestronglyMeasurable hM.aemeasurable]
  have hInd : U.indicator (V ∘ P) = V ∘ P := by
    funext x
    by_cases hx : x∈U
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx]
    have hE : P x=0 ∨ P x=1 := by
      change ¬P x∈Ioo (0:ℝ) 1 at hx
      have hLo := cdf_nonneg (stringMeasure m hm hc) x
      have hHi := cdf_le_one (stringMeasure m hm hc) x
      rcases hLo.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm hHi (le_of_not_gt fun hh => hx ⟨h,hh⟩))
    simp [V,stringSlope_zero_ends (P x) hE]
  rw [← IntegrableOn,← integrable_indicator_iff hU,hInd]

/-- Pull back the normalized weighted measure to physical length. -/
theorem stringSlope_weighted_integral_volume {v : ℝ → ℝ} (hv : Measurable v) :
    (∫ x, bridgeWeight (cdf (stringMeasure m hm hc) x)^2 * v (cdf (stringMeasure m hm hc) x)) =
      halfMeanDistance m hm hc * ∫ p, v p ∂stringTheta m hm hc := by
  let μ := stringMeasure m hm hc
  let ν := quantileMeasure μ
  let V (p : ℝ) := bridgeWeight p^2*v p
  have hV : Measurable V := by unfold V bridgeWeight; fun_prop
  have h0 : V 0=0 := by norm_num [V,bridgeWeight]
  have h1 : V 1=0 := by norm_num [V,bridgeWeight]
  change (∫ x, V (cdf μ x))=_
  rw [← quantileMeasure_integral_cdf hV h0 h1]
  have h := stringStieltjes_weighted_integral m hm hc V MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  rw [h]
  congr 1
  rw [← stringThetaUnit_map,stringSlope_measurableEmbedding.integral_map,
    stringSlope_measurableEmbedding.integral_map]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    change bridgeWeight p^2*v p/bridgeWeight p^2=v p
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (bridgeWeight_pos p.property).ne')]

/-- Lift a probability-coordinate slope to the derivative on physical length. -/
def stringPhysicalSlope (v : UnitPoint → ℝ) (x : ℝ) : ℝ :=
  let p := cdf (stringMeasure m hm hc) x
  bridgeWeight p*stringSlopeExtend v p

theorem stringPhysicalSlope_memLp_iff {v : UnitPoint → ℝ} (hv : Measurable v) :
    MemLp (stringPhysicalSlope m hm hc v) 2 volume ↔ MemLp v 2 (stringThetaUnit m hm hc) := by
  have he := stringSlopeExtend_measurable hv
  have hd : Measurable (stringPhysicalSlope m hm hc v) := by
    have hP : Measurable (cdf (stringMeasure m hm hc) : ℝ → ℝ) := cdf_continuous.measurable
    have hw : Measurable bridgeWeight := by unfold bridgeWeight; fun_prop
    exact (hw.mul he).comp hP
  rw [← stringSlope_integrable_sq_iff hd,← stringSlopeExtend_memLp m hm hc,
    ← stringSlope_integrable_sq_iff he]
  simp only [stringPhysicalSlope,mul_pow]
  exact stringSlope_weighted_integrable_volume m hm hc (he.pow_const 2)

theorem stringPhysicalSlope_integral_sq {v : UnitPoint → ℝ} (hv : Measurable v) :
    (∫ x, (stringPhysicalSlope m hm hc v x)^2) =
      halfMeanDistance m hm hc * (∫ p, (v p)^2 ∂stringThetaUnit m hm hc) := by
  simp only [stringPhysicalSlope,mul_pow]
  rw [stringSlope_weighted_integral_volume m hm hc ((stringSlopeExtend_measurable hv).pow_const 2)]
  congr 1
  rw [← stringThetaUnit_map,stringSlope_measurableEmbedding.integral_map]
  simp only [stringSlopeExtend_apply]

end
end PersymmetricExtremals.Chains.StringMeasure
