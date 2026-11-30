import PersymmetricExtremals.Chains.SineContinuum.ThetaComplement
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

namespace PersymmetricExtremals.Chains.SineContinuum

open Real
noncomputable section

/-- Doubling the imaginary parameter squares the nome. -/
theorem thetaThree_mul_thetaFour {v : ℝ} (hv : 0 < v) :
    thetaThree v * thetaFour v = thetaFour (2 * v)^2 := by
  have hv' : 0 < 2 * v := by positivity
  have h : (thetaThree v * thetaFour v)^2 = (thetaFour (2 * v)^2)^2 := by
    rw [mul_pow, thetaThree_duplication hv, thetaFour_duplication hv]
    linear_combination theta_quartic hv'
  have hpos : 0 ≤ thetaThree v * thetaFour v :=
    mul_nonneg (gaussianTheta_positive 0 hv).le (thetaFour_positive hv).le
  exact (sq_eq_sq₀ hpos (sq_nonneg _)).mp h

theorem thetaThree_eq_jacobiTheta (v : ℝ) :
    (thetaThree v : ℂ) = jacobiTheta ((v : ℂ) * Complex.I) := by
  unfold thetaThree gaussianTheta jacobiTheta
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro j
  simp only [gaussianThetaTerm, add_zero, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_intCast]
  congr 1
  linear_combination -(↑Real.pi : ℂ) * (j : ℂ)^2 * (v : ℂ) * Complex.I_sq

/-- Jacobi inversion for the parameter of the complete elliptic integral. -/
theorem theta_nome_inversion {v : ℝ} (hv : 0 < v) :
    let p := thetaTwo v ^ 4 / thetaThree v ^ 4
    0 < p ∧ p < 1 ∧
      1 - p = thetaFour v ^ 4 / thetaThree v ^ 4 ∧
      PersymmetricExtremals.Operators.SineJacobi.ellipticK (sqrt p) =
        (π / 2) * thetaThree v ^ 2 ∧
      PersymmetricExtremals.Operators.SineJacobi.ellipticK (sqrt (1 - p)) =
        v * PersymmetricExtremals.Operators.SineJacobi.ellipticK (sqrt p) := by
  have h3 : 0 < thetaThree v := gaussianTheta_positive 0 hv
  have hp : thetaTwo v ^ 4 / thetaThree v ^ 4 = thetaModulus v ^ 2 := by
    rw [thetaModulus, div_pow]
    ring
  dsimp only
  rw [hp, sqrt_sq (thetaModulus_positive hv).le, thetaModulus_complement_sqrt hv]
  refine ⟨sq_pos_of_pos (thetaModulus_positive hv), ?_, ?_, theta_ellipticK hv,
    theta_elliptic_ratio hv⟩
  · nlinarith [thetaModulus_positive hv, thetaModulus_lt_one hv]
  · rw [← hp]
    field_simp
    linear_combination theta_quartic hv

end
end PersymmetricExtremals.Chains.SineContinuum
