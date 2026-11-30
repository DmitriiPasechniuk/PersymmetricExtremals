import PersymmetricExtremals.Jacobi.EquationUniqueness
import PersymmetricExtremals.Jacobi.Degree

/-! The shifted Jacobi polynomials reflect by exchanging their two
parameters and adjusting the endpoint normalization. The proof uses the
polynomial differential equation and its endpoint uniqueness.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Polynomial

/-- Reflection of a shifted Jacobi polynomial solves the parameter-exchanged Jacobi equation.
-/
theorem reflected_residual {a b : ℝ} (ha : -1<a) (n : ℕ) :
    equationResidual b a n ((shiftedPolynomial a b n).comp (1-X))=0 := by
  -- Work with the polynomial composition.
  apply Polynomial.funext
  intro t
  rw [equationResidual_eval]
  simp only [derivative_comp_one_sub_X,derivative_neg,eval_neg,neg_neg,
    eval_comp,eval_sub,eval_one,eval_X,eval_zero]
  have h := shiftedPolynomial_equation_eval (b := b) ha n (1-t)
  dsimp only at h
  linear_combination h

/-- The endpoint-normalized Jacobi polynomials have the exact parameter-reflection identity.
-/
theorem shiftedPolynomial_reflection {a b : ℝ} (ha : -1<a) (hb : -1<b) (n : ℕ) :
    (shiftedPolynomial a b n).comp (1-X)=
      C ((shiftedPolynomial a b n).eval 1)*shiftedPolynomial b a n := by
  -- The scalar is the opposite-endpoint value, keeping the normalization of the finite series.
  apply equation_unique hb n _ _ (reflected_residual ha n)
  · rw [equationResidual_const_mul,shiftedPolynomial_residual hb n,mul_zero]
  · simp only [eval_comp,eval_sub,eval_one,eval_X,sub_zero,eval_mul,eval_C,
      shiftedPolynomial_zero,mul_one]

/-- The two opposite-endpoint Jacobi values multiply to one.
-/
theorem reflection_factor_product {a b : ℝ} (ha : -1<a) (hb : -1<b) (n : ℕ) :
    (shiftedPolynomial a b n).eval 1*(shiftedPolynomial b a n).eval 1=1 := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval 1) (shiftedPolynomial_reflection ha hb n)
  simpa only [eval_comp,eval_sub,eval_one,eval_X,sub_self,shiftedPolynomial_zero,eval_mul,eval_C] using h.symm

/-- The normalized Jacobi reflection factor never vanishes.
-/
theorem reflection_factor_ne_zero {a b : ℝ} (ha : -1<a) (hb : -1<b) (n : ℕ) :
    (shiftedPolynomial a b n).eval 1≠0 := by
  intro hz
  have h := reflection_factor_product ha hb n
  rw [hz,zero_mul] at h
  norm_num at h

/-- Reflection identifies the complete real zero sets of the two Jacobi parameter orders.
-/
theorem reflected_zero_iff {a b t : ℝ} (ha : -1<a) (hb : -1<b) (n : ℕ) :
    (shiftedPolynomial a b n).eval (1-t)=0 ↔ (shiftedPolynomial b a n).eval t=0 := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval t) (shiftedPolynomial_reflection ha hb n)
  simp only [eval_comp,eval_sub,eval_one,eval_X,eval_mul,eval_C] at h
  rw [h,mul_eq_zero,or_iff_right (reflection_factor_ne_zero ha hb n)]

end
end PersymmetricExtremals.Jacobi
