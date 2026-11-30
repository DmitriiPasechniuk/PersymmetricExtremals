import PersymmetricExtremals.Chains.SineContinuum.CuspThetaModularEisenstein
import PersymmetricExtremals.Chains.SineContinuum.ThetaArticle

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex
open UpperHalfPlane hiding I
open scoped Real

noncomputable section

/-- The cubic theta expression for the normalized Eisenstein series at an
imaginary argument. -/
def cuspThetaE6Axis (r : ℝ) : ℝ :=
  let A := thetaTwo r ^ 4
  let B := thetaFour r ^ 4
  let C := thetaThree r ^ 4
  (A+C)*(C+B)*(B-A)/2

theorem cuspThetaEisenstein_imaginary (r : ℝ) :
    (cuspThetaE6Axis r : ℂ) = cuspThetaEisenstein (cuspImaginary r) := by
  obtain ⟨h₂,h₃,h₄⟩ := cuspComplexTheta_imaginary r
  dsimp only [cuspThetaEisenstein, cuspThetaE6Axis]
  rw [h₂,h₃,h₄]
  push_cast
  rfl

private theorem cuspThetaE6Axis_half {r : ℝ} (hr : 0 < r) :
    let A := thetaTwo r ^ 4
    let C := thetaThree r ^ 4
    cuspThetaE6Axis (r/2) = (A+C)*((A+C)^2-36*A*C) := by
  have hr₂ : 0 < r/2 := by positivity
  have hT := thetaTwo_duplication hr₂
  have h₃ := thetaThree_duplication hr₂
  have h₄ := thetaFour_duplication hr₂
  rw [show 2*(r/2)=r by ring] at hT h₃ h₄
  dsimp only [cuspThetaE6Axis]
  rw [show thetaTwo (r/2)^4 = (thetaTwo (r/2)^2)^2 by ring,
    show thetaThree (r/2)^4 = (thetaThree (r/2)^2)^2 by ring,
    show thetaFour (r/2)^4 = (thetaFour (r/2)^2)^2 by ring,
    hT,h₃,h₄]
  ring

private theorem cuspThetaE6Axis_double {r : ℝ} (hr : 0 < r) :
    let B := thetaFour r ^ 4
    let C := thetaThree r ^ 4
    cuspThetaE6Axis (2*r) = (B+C)*(36*B*C-(B+C)^2)/64 := by
  have h₃ := thetaThree_duplication hr
  have h₄ := thetaFour_duplication hr
  have h2θ : thetaTwo (2*r)^2 = (thetaThree r^2-thetaFour r^2)/2 := by linarith
  have h3θ : thetaThree (2*r)^2 = (thetaThree r^2+thetaFour r^2)/2 := by linarith
  have h4θ := (thetaThree_mul_thetaFour hr).symm
  dsimp only [cuspThetaE6Axis]
  rw [show thetaTwo (2*r)^4 = (thetaTwo (2*r)^2)^2 by ring,
    show thetaThree (2*r)^4 = (thetaThree (2*r)^2)^2 by ring,
    show thetaFour (2*r)^4 = (thetaFour (2*r)^2)^2 by ring,
    h2θ,h3θ,h4θ]
  ring

theorem cuspThetaE6Axis_triangular_combination {r : ℝ} (hr : 0 < r) :
    let A := thetaTwo r ^ 4
    let B := thetaFour r ^ 4
    let C := thetaThree r ^ 4
    (-cuspThetaE6Axis (r/2)+33*cuspThetaE6Axis r-32*cuspThetaE6Axis (2*r))/504 =
      A^3/16 + A*B*C/16 := by
  rw [cuspThetaE6Axis_half hr,cuspThetaE6Axis_double hr]
  dsimp only [cuspThetaE6Axis]
  rw [theta_quartic hr]
  ring

theorem cuspThetaE6Axis_signed_combination {r : ℝ} (hr : 0 < r) :
    let A := thetaTwo r ^ 4
    let B := thetaFour r ^ 4
    (16*cuspThetaE6Axis (r/2)-1040*cuspThetaE6Axis r+1024*cuspThetaE6Axis (2*r))/504 =
      A*B*(A-B) := by
  rw [cuspThetaE6Axis_half hr,cuspThetaE6Axis_double hr]
  dsimp only [cuspThetaE6Axis]
  rw [theta_quartic hr]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
