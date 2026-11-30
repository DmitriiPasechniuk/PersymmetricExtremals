import PersymmetricExtremals.Chains.SineContinuum.SpatialEnergyLinearization
import PersymmetricExtremals.Chains.StringMeasure.BridgeTopLevel

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory StringMeasure
open scoped ENNReal

noncomputable section

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

theorem spatialHellingerConstant_eq_norm : spatialHellingerConstant θ=
    bridgeHellingerConstant θ canonicalBridgeMeasure := by
  unfold spatialHellingerConstant bridgeHellingerConstant
  rw [bridgeSampling_norm_top θ,bridgeSampling_norm_top canonicalBridgeMeasure]

/-- Formula (4.2) in the order on extended nonnegative energies.
Adding the finite canonical energy to the right-hand side is equivalent to
subtracting it from the extended left-hand side. -/
theorem spatialEnergy_linearization :
    ENNReal.ofReal ((measureEnergy canonicalBridgeMeasure (1/4)).toReal-
      ((∫ s, spatialNormal s ∂θ)-(∫ s, spatialNormal s ∂canonicalBridgeMeasure))+
      (∫ s, spatialZ s/2-spatialHellingerConstant θ/8*spatialQuadraticProfile s
        ∂(bridgeHellinger θ canonicalBridgeMeasure)))≤measureEnergy θ (1/4) := by
  rw [spatialHellingerConstant_eq_norm θ]
  exact spatialEnergy_linearization_norm θ

end
end PersymmetricExtremals.Chains.SineContinuum
