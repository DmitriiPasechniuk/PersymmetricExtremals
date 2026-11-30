import PersymmetricExtremals.Chains.SineContinuum.SpatialGapModeData
import PersymmetricExtremals.Chains.SineContinuum.SpatialLinearizationProfiles
import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeTopLevel
import PersymmetricExtremals.Chains.SineContinuum.NormalProfileWeights

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum StringMeasure MeasureTheory Real Set
open scoped BigOperators

noncomputable section

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

/-- Index `j` represents the prefix through printed mode `j+1`. -/
def spatialDefectPrefix (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j+1), ((bridgeCovarianceData θ).eigenvalue i-canonicalBridgeLevel i)

/-- Index zero begins at printed mode three. -/
def spatialDefectSummand (j : ℕ) : ℝ :=
  profileDelta (j+3)*max (spatialDefectPrefix θ (j+2)) 0

def spatialSigmaConstant : ℝ := (21/500:ℝ)*canonicalBridgeSigma 1+(1/250:ℝ)*canonicalBridgeSigma 2

/-- The exact spectral defect from §5.3. -/
def spatialSpectralDefect : ℝ :=
  (∑' j, spatialDefectSummand θ j)+2*spatialSigmaConstant*spatialSigmaGap θ+
    max (spatialHellingerConstant θ-2) 0/4*sSup (range spatialZ)

/-- The defect is a function of the sorted spectrum alone. -/
theorem spatialSpectralDefect_of_same_spectrum (ν : Measure UnitPoint) [IsProbabilityMeasure ν]
    (h : ∀ j, (bridgeCovarianceData θ).eigenvalue j=(bridgeCovarianceData ν).eigenvalue j) :
    spatialSpectralDefect θ=spatialSpectralDefect ν := by
  have hC : spatialHellingerConstant θ=spatialHellingerConstant ν := by
    unfold spatialHellingerConstant
    rw [← bridge_sorted_levels_eq θ 0,← bridge_sorted_levels_eq ν 0,h 0]
  simp only [spatialSpectralDefect,spatialDefectSummand,spatialDefectPrefix,spatialSigmaGap,
    spatialSigmaDistance,h,hC]

/-- Coincidence with the canonical spectrum makes every contribution to the defect vanish. -/
theorem spatialSpectralDefect_zero_of_levels
    (h : ∀ j, (bridgeCovarianceData θ).eigenvalue j=canonicalBridgeLevel j) :
    (∀ j, spatialDefectPrefix θ j=0) ∧ spatialSigmaGap θ=0 ∧
    spatialHellingerConstant θ=2 ∧ HasSum (spatialDefectSummand θ) 0 ∧ spatialSpectralDefect θ=0 := by
  have hPrefix (j : ℕ) : spatialDefectPrefix θ j=0 := by
    simp only [spatialDefectPrefix,h,sub_self,Finset.sum_const_zero]
  have hSigma : spatialSigmaGap θ=0 := by
    simp only [spatialSigmaGap,spatialSigmaDistance,h,canonicalBridgeLevel,
      canonicalBridgeSigma,sub_self,abs_zero,max_self]
  have hTop : (bridgeIntegralData θ).eigenvalue 0=1/2 := by
    rw [← bridge_sorted_levels_eq θ 0,h 0,canonicalBridgeLevel,canonicalBridgeDegree]
    norm_num
  have hC : spatialHellingerConstant θ=2 := by
    rw [spatialHellingerConstant,hTop,canonicalBridge_first_level,← two_mul,mul_pow,
      sq_sqrt (by norm_num : (0:ℝ)≤1/2)]
    norm_num
  have hZero : spatialDefectSummand θ = fun _ => 0 := by
    funext j
    simp only [spatialDefectSummand,hPrefix,max_self,mul_zero]
  refine ⟨hPrefix,hSigma,hC,by rw [hZero]; exact hasSum_zero,?_⟩
  simp [spatialSpectralDefect,hZero,hSigma,hC]

end
end PersymmetricExtremals.Chains.SineContinuum
