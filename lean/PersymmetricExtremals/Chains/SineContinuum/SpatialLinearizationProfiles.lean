import PersymmetricExtremals.Chains.SineContinuum.SpatialQuadraticProfile
import PersymmetricExtremals.Chains.StringMeasure.StringBridgePositiveSpectrum

namespace PersymmetricExtremals.Chains.SineContinuum

open Real MeasureTheory StringMeasure

noncomputable section

/-- The normal in (4.1), built from the spatial profiles. -/
def spatialNormal (p : UnitPoint) : ℝ := spatialZ p/2-spatialQuadraticProfile p/2

/-- The coefficient in (4.1) uses the leading levels of the two bridge kernels. -/
def spatialHellingerConstant (θ : Measure UnitPoint) [IsProbabilityMeasure θ] : ℝ :=
  (sqrt ((bridgeIntegralData θ).eigenvalue 0)+sqrt ((bridgeIntegralData canonicalBridgeMeasure).eigenvalue 0))^2

end
end PersymmetricExtremals.Chains.SineContinuum
