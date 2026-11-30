import PersymmetricExtremals.Chains.GroundState.ConvolutionHalves
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace PersymmetricExtremals.Chains.GroundState
noncomputable section
open PersymmetricExtremals.Chains.Continuum PersymmetricExtremals.Chains.Sobolev Set MeasureTheory Real
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- The derivative of the exponential convolution: right half minus left half. -/
def convolutionSlope (j : ℝ → ℝ) (x : ℝ) : ℝ := rightGreen j x-leftGreen j x

/-- Absolute continuity on an interval: `AbsolutelyContinuousOnInterval
(convolutionSlope j) a b`.
-/
theorem convolutionSlope_locallyAC {j : ℝ → ℝ} (hj : Integrable j) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (convolutionSlope j) a b := by
  apply ((rightGreen_locallyAC hj a b).sub (leftGreen_locallyAC hj a b)).congr
  intro x _
  rfl

/-- Continuity: `Continuous (convolutionSlope j)`. -/
theorem convolutionSlope_continuous {j : ℝ → ℝ} (hj : Integrable j) : Continuous (convolutionSlope j) :=
  locallyAC_continuous (convolutionSlope_locallyAC hj)

/-- The eventual or almost-everywhere property `∀ᵐ x, HasDerivAt (H1.rep
(convolution j)) (convolutionSlope j x) x`.
-/
theorem convolution_derivative_ae {j : ℝ → ℝ} (hj : Integrable j) :
    ∀ᵐ x, HasDerivAt (packingRep (convolution j)) (convolutionSlope j x) x := by
  have he : (fun x => leftGreen j x+rightGreen j x)=packingRep (convolution j) :=
    funext (fun x => (convolution_halves hj x).symm)
  filter_upwards [leftGreen_derivative_ae hj,rightGreen_derivative_ae hj] with x hl hr
  have hd := hl.add hr
  change HasDerivAt (fun x => leftGreen j x+rightGreen j x)
    ((-leftGreen j x+j x)+(rightGreen j x-j x)) x at hd
  rw [he] at hd
  convert hd using 1
  dsimp [convolutionSlope]
  ring

/-- The derivative `HasDerivAt (packingRep (convolution j))
(convolutionSlope j x) x`.
-/
theorem convolution_hasDerivAt {j : ℝ → ℝ} (hj : Integrable j) (x : ℝ) :
    HasDerivAt (packingRep (convolution j)) (convolutionSlope j x) x :=
  locallyAC_hasDerivAt_of_continuous (packingRep_regular (convolution j)).locally_ac
    (convolution_derivative_ae hj) (convolutionSlope_continuous hj) x

/-- The eventual or almost-everywhere property `∀ᵐ x, HasDerivAt
(convolutionSlope j) (packingRep (convolution j) x-2*j x) x`.
-/
theorem convolution_second_derivative_ae {j : ℝ → ℝ} (hj : Integrable j) :
    ∀ᵐ x, HasDerivAt (convolutionSlope j) (packingRep (convolution j) x-2*j x) x := by
  filter_upwards [leftGreen_derivative_ae hj,rightGreen_derivative_ae hj] with x hl hr
  have hd := hr.sub hl
  change HasDerivAt (convolutionSlope j)
    ((rightGreen j x-j x)-(-leftGreen j x+j x)) x at hd
  convert hd using 1
  rw [convolution_halves hj]
  ring

end
end PersymmetricExtremals.Chains.GroundState
