import PersymmetricExtremals.Chains.StringMeasure.StringSlopeReconstruction

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal InnerProductSpace
noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

/-- Integration against the string measure is integration against `ρ dy`. -/
theorem stringMeasure_integral_density (f : ℝ → ℝ) :
    (∫ x, f x ∂stringMeasure m hm hc) = ∫ x, f x * stringDensity m hm hc x := by
  unfold stringMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (stringDensity_measurable m hm hc).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ENNReal.toReal_ofReal (stringDensity_nonneg m hm hc y), smul_eq_mul, mul_comm]

/-- The quadratic identities in the proof of the Green diagonal lemma, for the
normalized gap slope of a centered test, and the surjectivity of that slope. -/
theorem stringQuadratic_identities :
    let Θ := stringThetaUnit m hm hc
    let b := halfMeanDistance m hm hc
    (∀ (g : ℝ → ℝ) (hg : StringMeanZeroDomain m hm hc g),
      let φ := stringQuantileSlopeLp m hm hc hg.1
      (∀ p : UnitPoint, stringTheta m hm hc {(p:ℝ)} = 0 →
        g (stringQuantile m hm hc p) = b * ⟪bridgeCut Θ p, φ⟫_ℝ) ∧
      (∫ x, (g x)^2 * stringDensity m hm hc x) = b^2 * ⟪φ, bridgeIntegralOperator Θ φ⟫_ℝ ∧
      b * ‖φ‖^2 ≤ ∫ x, (deriv g x)^2 ∧
      (StringAffineGaps m hm hc g → b * ‖φ‖^2 = ∫ x, (deriv g x)^2)) ∧
    ∀ ψ : BridgeL2 Θ, ∃ g : ℝ → ℝ, ∃ hg : StringMeanZeroDomain m hm hc g,
      StringAffineGaps m hm hc g ∧ stringQuantileSlopeLp m hm hc hg.1 = ψ := by
  intro Θ b
  refine ⟨fun g hg => ⟨fun p hp => stringQuantileSlope_pairing m hm hc hg p hp, ?_,
    (stringQuantileSlope_energy m hm hc hg.1).1, (stringQuantileSlope_energy m hm hc hg.1).2⟩,
    stringQuantileSlope_surjective⟩
  rw [← stringMeasure_integral_density m hm hc (fun x => (g x)^2)]
  exact stringQuantileSlope_mass m hm hc hg

end
end PersymmetricExtremals.Chains.StringMeasure
