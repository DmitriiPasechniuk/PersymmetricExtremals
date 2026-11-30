import PersymmetricExtremals.Jacobi.ShiftedPolynomial

/-! The Jacobi polynomial has its exact value and first two derivatives
at the normalization endpoint. These are polynomial derivatives,
not coefficients of an unrelated formal series.
Source: the hypergeometric coefficient recurrence and polynomial differentiation.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Polynomial Complex
set_option backward.isDefEq.respectTransparency false

/-- The zeroth Jacobi hypergeometric coefficient is one.
-/
theorem coefficient_zero (a b : ℂ) (n : ℕ) : coefficient a b n 0=1 := by
  simp [coefficient,ordinaryHypergeometricCoefficient]

/-- The shifted Jacobi polynomial has value one at zero.
-/
theorem shiftedPolynomial_zero (a b : ℝ) (n : ℕ) : (shiftedPolynomial a b n).eval 0=1 := by
  rw [← coeff_zero_eq_eval_zero,shiftedPolynomial_coeff,coefficient_zero,Complex.one_re]

/-- The first shifted Jacobi derivative at zero has its exact finite formula.
-/
theorem shiftedPolynomial_derivative_zero {a b : ℝ} (ha : -1<a) (n : ℕ) :
    (shiftedPolynomial a b n).derivative.eval 0= -(n:ℝ)*(n+a+b+1)/(a+1) := by
  have h := real_coefficient_equation (b := b) ha n 0
  simp only [Nat.cast_zero,zero_add,add_zero,zero_sub,coefficient_zero,Complex.one_re,mul_one] at h
  rw [← coeff_zero_eq_eval_zero,coeff_derivative,shiftedPolynomial_coeff]
  norm_num only [Nat.cast_zero,zero_add,Nat.cast_one,mul_one]
  apply (eq_div_iff (show a+1≠0 by linarith)).mpr
  linear_combination h

end
end PersymmetricExtremals.Jacobi
