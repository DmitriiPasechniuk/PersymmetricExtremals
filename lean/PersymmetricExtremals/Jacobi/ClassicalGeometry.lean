import PersymmetricExtremals.Jacobi.Classical
import PersymmetricExtremals.Finite.Persymmetric
import PersymmetricExtremals.Finite.PolynomialIdentification

namespace PersymmetricExtremals.Jacobi

open Polynomial
open scoped BigOperators Interval

noncomputable section

theorem classical_natDegree {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    (classical a b n).natDegree = n := by
  have h : ((C (1/2) * (1 - X) : ℝ[X])).natDegree = 1 := by
    rw [natDegree_C_mul (by norm_num)]
    rw [show (1-X : ℝ[X]) = -(X - C (1 : ℝ)) by simp, natDegree_neg, natDegree_X_sub_C]
  change (C (endpointBinomial a n) * (shiftedPolynomial a b n).comp
      (C (1/2) * (1-X))).natDegree = n
  rw [natDegree_C_mul (endpointBinomial_pos ha n).ne', natDegree_comp, h,
    shiftedPolynomial_natDegree ha hb, mul_one]

theorem classical_eq_nodes_polynomial {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    classical a b n = C (classical a b n).leadingCoeff * (nodes a b ha hb n).polynomial := by
  let P := classical a b n
  have hP : P ≠ 0 := by
    intro h
    have hz := classical_one a b n
    change P.eval 1 = _ at hz
    rw [h, eval_zero] at hz
    exact (endpointBinomial_pos ha n).ne' hz.symm
  have hc := leadingCoeff_ne_zero.mpr hP
  have hmon : (C P.leadingCoeff⁻¹ * P).Monic := by
    rw [mul_comm]
    exact monic_mul_leadingCoeff_inv hP
  have hdeg : (C P.leadingCoeff⁻¹ * P).natDegree = n := by
    rw [natDegree_C_mul (inv_ne_zero hc)]
    exact classical_natDegree ha hb n
  have hp : C P.leadingCoeff⁻¹ * P = (nodes a b ha hb n).polynomial := by
    apply (nodes a b ha hb n).eq_polynomial hmon hdeg
    intro i
    rw [eval_mul, eval_C, (classical_zero_iff ha hb n _).mpr ⟨i, rfl⟩, mul_zero]
  change P = C P.leadingCoeff * (nodes a b ha hb n).polynomial
  rw [← hp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

theorem classical_simple_roots {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) (i : Fin (n + 1)) :
    (classical a b (n + 1)).derivative.eval ((nodes a b ha hb (n + 1)).value i) ≠ 0 := by
  have hc : (classical a b (n + 1)).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_ne_zero]
    intro h
    have hz := classical_one a b (n + 1)
    rw [h, eval_zero] at hz
    exact (endpointBinomial_pos ha (n + 1)).ne' hz.symm
  conv_lhs => rw [classical_eq_nodes_polynomial ha hb (n + 1), derivative_C_mul, eval_mul, eval_C]
  exact mul_ne_zero hc ((nodes a b ha hb (n + 1)).derivative_ne_zero i)

theorem classical_orthogonal_shifted {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < n) :
    ∫ t in (0 : ℝ)..1, weight a b t * ((classical a b n).eval (1 - 2 * t) * q.eval t) = 0 := by
  have he (t : ℝ) : weight a b t * ((classical a b n).eval (1 - 2 * t) * q.eval t) =
      endpointBinomial a n * (weight a b t * ((shiftedPolynomial a b n).eval t * q.eval t)) := by
    rw [classical_eval, show (1 - (1 - 2 * t)) / 2 = t by ring]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, shiftedPolynomial_orthogonal_lower ha hb hq, mul_zero]

end
end PersymmetricExtremals.Jacobi
