import PersymmetricExtremals.Jacobi.CoefficientEquation
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The same Jacobi family is expressed in the coordinate t=(1-x)/2.
Its real polynomial obeys the full Sturm--Liouville polynomial equation.
Source: the hypergeometric Jacobi equation, DLMF 18.8.1 and 18.5.7.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Polynomial Complex Set
open scoped Nat
set_option backward.isDefEq.respectTransparency false

/-- The real normalized Jacobi polynomial in the shifted coordinate t=(1-x)/2.
-/
def shiftedPolynomial (a b : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ k∈Finset.range (n+1),C (coefficient (a:ℂ) (b:ℂ) n k).re*X^k

/-- Every coefficient of the shifted real polynomial is the real part of the hypergeometric coefficient.
-/
theorem shiftedPolynomial_coeff (a b : ℝ) (n k : ℕ) :
    (shiftedPolynomial a b n).coeff k=(coefficient (a:ℂ) (b:ℂ) n k).re := by
  -- Beyond the finite polynomial degree the terminating coefficient vanishes as well.
  classical
  simp only [shiftedPolynomial,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · have hn : n<k := by
      have hh : n+1≤k := by simpa only [Finset.mem_range,not_lt] using hk
      omega
    rw [coefficient_terminates _ _ hn,Complex.zero_re]

/-- The shifted polynomial evaluates to the normalized Jacobi function at the affine coordinate `1 - 2t`.
-/
theorem shiftedPolynomial_eval (a b t : ℝ) (n : ℕ) :
    (shiftedPolynomial a b n).eval t=realNormalized a b n (1-2*t) := by
  -- Both sides use the same coefficients; the real coordinate is the only substitution.
  rw [realNormalized,normalized_eq_sum]
  simp only [shiftedPolynomial,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  have he : (1-((1-2*t:ℝ):ℂ))/2=(t:ℂ) := by push_cast; ring
  rw [he]
  simp only [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero]

/-- The Euler derivative X*p' has coefficient k*p_k.
-/
theorem euler_coeff (p : Polynomial ℝ) (k : ℕ) :
    (X*p.derivative).coeff k=(k:ℝ)*p.coeff k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul,coeff_derivative]; push_cast; ring

/-- The second Euler term X^2*p'' has coefficient k*(k-1)*p_k, with real subtraction even at k=0.
-/
theorem second_euler_coeff (p : Polynomial ℝ) (k : ℕ) :
    (X*(X*p.derivative.derivative)).coeff k=(k:ℝ)*(k-1)*p.coeff k := by
  -- This product-rule identity includes the two boundary coefficient degrees automatically.
  have he : X*(X*p.derivative).derivative=X*p.derivative+X*(X*p.derivative.derivative) := by
    rw [derivative_mul,derivative_X,one_mul]
    ring
  have h := congrArg (fun q : Polynomial ℝ => q.coeff k) he
  rw [euler_coeff,euler_coeff,coeff_add,euler_coeff] at h
  linarith

/-- The shifted real Jacobi polynomial satisfies its exact polynomial differential equation.
-/
theorem shiftedPolynomial_equation {a b : ℝ} (ha : -1<a) (n : ℕ) :
    let q := shiftedPolynomial a b n
    X*q.derivative.derivative-X*(X*q.derivative.derivative)+C (a+1)*q.derivative-
      C (a+b+2)*(X*q.derivative)+C ((n:ℝ)*(n+a+b+1))*q=0 := by
  -- The equation is proved for the finite polynomial.
  dsimp only
  ext k
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_zero,euler_coeff,second_euler_coeff,
    coeff_derivative,shiftedPolynomial_coeff]
  linear_combination real_coefficient_equation (b := b) ha n k

end
end PersymmetricExtremals.Jacobi
