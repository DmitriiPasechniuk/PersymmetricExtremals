import PersymmetricExtremals.Chains.StringMeasure.StringQuantileWeight
import PersymmetricExtremals.Chains.StringMeasure.BridgeSpace
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

namespace PersymmetricExtremals.Chains.StringMeasure

open Set MeasureTheory GroundState
open scoped ENNReal

noncomputable section

variable (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

/-- Density of the absolutely continuous part of the weighted quantile. -/
def stringThetaDensity (p : ℝ) : ℝ :=
  ((stringTheta m hm hc).rnDeriv volume p).toReal

theorem stringTheta_literal_formula :
    stringTheta m hm hc = (ENNReal.ofReal (halfMeanDistance m hm hc))⁻¹ •
      (quantileMeasure (stringMeasure m hm hc)).withDensity
        (fun p => ENNReal.ofReal (bridgeWeight p^2)) := by
  let := stringQuantileMeasure_finite m hm hc
  have hM := stringWeightedQuantileMass_eq m hm hc
  unfold stringTheta
  rw [← hM, ENNReal.ofReal_toReal quantileWeight_mass_finite.ne]
  congr 2
  funext p
  by_cases h : 0 ≤ p*(1-p)
  · rw [bridgeWeight, Real.sq_sqrt h]
    rfl
  · have hp : p*(1-p) ≤ 0 := le_of_not_ge h
    rw [quantileWeight, ENNReal.ofReal_eq_zero.mpr hp, bridgeWeight, Real.sqrt_eq_zero_of_nonpos hp]
    simp

/-- The normalized measure on the open interval subtype used by the operators. -/
def stringThetaUnit : Measure UnitPoint :=
  (stringTheta m hm hc).comap Subtype.val

theorem stringThetaUnit_map : (stringThetaUnit m hm hc).map Subtype.val = stringTheta m hm hc := by
  rw [stringThetaUnit, (MeasurableEmbedding.subtype_coe measurableSet_Ioo).map_comap, Subtype.range_coe]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change stringTheta m hm hc (Ioo (0 : ℝ) 1)ᶜ = 0
  unfold stringTheta quantileMeasure
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_Ioo.compl,
    Measure.restrict_restrict measurableSet_Ioo.compl, compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure, mul_zero]

instance stringThetaUnit_probability : IsProbabilityMeasure (stringThetaUnit m hm hc) := by
  constructor
  have H := congrArg (fun μ : Measure ℝ => μ univ) (stringThetaUnit_map m hm hc)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at H
  exact H.trans (stringTheta_probability m hm hc).measure_univ

end
end PersymmetricExtremals.Chains.StringMeasure
