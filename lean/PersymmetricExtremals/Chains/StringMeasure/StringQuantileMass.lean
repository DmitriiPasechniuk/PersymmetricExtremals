import PersymmetricExtremals.Chains.StringMeasure.QuantileRadonNikodym
import PersymmetricExtremals.Chains.StringMeasure.QuantilePhysicalIntegral

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

/-- The half mean distance is the integral of w² against the quantile Stieltjes measure. -/
theorem stringQuantile_weight_integral :
    (∫ p, bridgeWeight p ^ 2 ∂quantileMeasure (stringMeasure m hm hc)) =
      halfMeanDistance m hm hc := by
  let ν := quantileMeasure (stringMeasure m hm hc)
  have he : ∀ p, ENNReal.ofReal (bridgeWeight p ^ 2) = quantileWeight p := by
    intro p
    by_cases hp : 0 ≤ p * (1 - p)
    · rw [bridgeWeight, Real.sq_sqrt hp]
      rfl
    · rw [bridgeWeight, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hp), quantileWeight,
        ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hp)]
      simp
  have hmeas : Measurable (fun p => bridgeWeight p ^ 2) := by
    unfold bridgeWeight
    fun_prop
  change (∫ p, bridgeWeight p ^ 2 ∂ν) = _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hmeas.aestronglyMeasurable]
  simp_rw [he]
  exact stringWeightedQuantileMass_eq m hm hc

/-- A quantile jump is a nondegenerate level interval of the distribution;
the two masses of its level are its length and its normalized weighted length. -/
theorem stringQuantile_gap_masses (p : UnitPoint) :
    let μ := stringMeasure m hm hc
    let Y := stringQuantile m hm hc
    ∃ r : ℝ, Y p ≤ r ∧ (cdf μ : ℝ → ℝ) ⁻¹' {(p:ℝ)} = Icc (Y p) r ∧
      Tendsto Y (𝓝[>] (p:ℝ)) (𝓝 r) ∧
      (quantileMeasure μ).real {(p:ℝ)} = r - Y p ∧
      (stringTheta m hm hc).real {(p:ℝ)} =
        bridgeWeight p ^ 2 / halfMeanDistance m hm hc * (r - Y p) ∧
      (0 < (stringTheta m hm hc).real {(p:ℝ)} ↔ Y p < r) := by
  obtain ⟨r, hr, hFiber, hLimit⟩ := stringQuantile_plateau m hm hc p.property
  obtain ⟨r', _, hLimit', hν, hθ⟩ := stringQuantile_atom m hm hc p.property
  have hEq : r' = r := tendsto_nhds_unique hLimit' hLimit
  subst r'
  refine ⟨r, hr, hFiber, hLimit, hν, hθ, ?_⟩
  rw [hθ]
  have hScale := div_pos (sq_pos_of_pos (bridgeWeight_pos p.property))
    (string_halfMeanDistance_pos m hm hc)
  rw [mul_pos_iff_of_pos_left hScale, sub_pos]

/-- Both the derivative of Y and the absolutely continuous density of dY
equal the positive reciprocal of the physical density almost everywhere. -/
theorem stringQuantile_derivative_density :
    let μ := stringMeasure m hm hc
    let Y := stringQuantile m hm hc
    let d := fun p => (stringDensity m hm hc (Y p))⁻¹
    ∀ᵐ p ∂unitMeasure, HasDerivAt Y (d p) p ∧
      ((quantileMeasure μ).rnDeriv volume p).toReal = d p ∧ 0 < d p := by
  intro μ Y d
  have hpos : ∀ᵐ y ∂unitMeasure.map Y, 0 < stringDensity m hm hc y := by
    change ∀ᵐ y ∂unitMeasure.map (quantile μ), 0 < stringDensity m hm hc y
    rw [quantile_map_volume]
    exact stringDensity_positive_ae m hm hc
  have hpos' : ∀ᵐ p ∂unitMeasure, 0 < stringDensity m hm hc (Y p) :=
    ae_of_ae_map (quantile_aemeasurable (μ := μ)) hpos
  filter_upwards [stringQuantile_derivative_ae m hm hc,
    stringQuantileMeasure_rnDeriv_ae m hm hc, hpos'] with p hD hR hP
  exact ⟨hD, hR, inv_pos.mpr hP⟩

/-- The distribution sends physical length on its unsaturated interval to dY,
and sends the physical probability measure to Lebesgue probability. -/
theorem stringQuantile_cdf_pushforwards :
    let μ := stringMeasure m hm hc
    let P := (cdf μ : ℝ → ℝ)
    (volume.restrict (P ⁻¹' Ioo (0:ℝ) 1)).map P = quantileMeasure μ ∧
      μ.map P = unitMeasure := by
  intro μ P
  refine ⟨?_, cdf_map_unitMeasure μ⟩
  exact (Measure.restrict_map cdf_continuous.measurable measurableSet_Ioo).symm

/-- Inverting the positive weight recovers the quantile Stieltjes measure. -/
theorem stringQuantile_measure_from_theta :
    let θ := stringTheta m hm hc
    quantileMeasure (stringMeasure m hm hc) =
      ENNReal.ofReal (halfMeanDistance m hm hc) •
        θ.withDensity (fun p => (ENNReal.ofReal (bridgeWeight p ^ 2))⁻¹) := by
  intro θ
  let ν := quantileMeasure (stringMeasure m hm hc)
  let w := fun p => ENNReal.ofReal (bridgeWeight p ^ 2)
  let b := ENNReal.ofReal (halfMeanDistance m hm hc)
  have hb : b ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (string_halfMeanDistance_pos m hm hc)
  have hbt : b ≠ ∞ := ENNReal.ofReal_ne_top
  have hw : Measurable w := by
    unfold w bridgeWeight
    fun_prop
  have hW₀ : ∀ᵐ p ∂ν, w p ≠ 0 := by
    unfold ν quantileMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    exact ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos (bridgeWeight_pos hp))
  have hW₁ : ∀ᵐ p ∂ν, w p ≠ ∞ := ae_of_all _ fun _ => ENNReal.ofReal_ne_top
  change ν = b • θ.withDensity (fun p => (w p)⁻¹)
  have hθ : θ = b⁻¹ • ν.withDensity w := stringTheta_literal_formula m hm hc
  rw [hθ, withDensity_smul_measure, withDensity_inv_same hw hW₀ hW₁,
    smul_smul, ENNReal.mul_inv_cancel hb hbt, one_smul]

end
end PersymmetricExtremals.Chains.StringMeasure
