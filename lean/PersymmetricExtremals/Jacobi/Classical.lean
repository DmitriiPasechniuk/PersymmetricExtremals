import PersymmetricExtremals.Jacobi.FiniteTrace
import PersymmetricExtremals.Jacobi.DerivativeIdentity
import PersymmetricExtremals.Jacobi.Reflection

namespace PersymmetricExtremals.Jacobi

open Polynomial
open scoped BigOperators

noncomputable section

/-- Generalized binomial coefficient `(a + n choose n)`. -/
def endpointBinomial (a : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval (a + 1) / n.factorial

private def affineVariable : ℝ[X] := C (1 / 2 : ℝ) * (1 - X)

/-- The classical Jacobi polynomial, in the variable on `[-1,1]`. -/
def classical (a b : ℝ) (n : ℕ) : ℝ[X] :=
  C (endpointBinomial a n) * (shiftedPolynomial a b n).comp affineVariable

theorem endpointBinomial_pos {a : ℝ} (ha : -1 < a) (n : ℕ) : 0 < endpointBinomial a n :=
  div_pos (ascPochhammer_pos _ _ (by linarith)) (by exact_mod_cast Nat.factorial_pos n)

theorem classical_eval (a b : ℝ) (n : ℕ) (x : ℝ) :
    (classical a b n).eval x = endpointBinomial a n * (shiftedPolynomial a b n).eval ((1 - x) / 2) := by
  simp [classical, affineVariable, div_eq_mul_inv, mul_comm]

theorem classical_one (a b : ℝ) (n : ℕ) :
    (classical a b n).eval 1 = endpointBinomial a n := by
  rw [classical_eval]
  simp [shiftedPolynomial_zero]

private theorem endpointBinomial_succ (a : ℝ) (n : ℕ) :
    endpointBinomial a (n + 1) * ((n : ℝ) + 1) = (a + 1) * endpointBinomial (a + 1) n := by
  unfold endpointBinomial
  rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem classical_derivative {a b : ℝ} (ha : -1 < a) (n : ℕ) :
    (classical a b (n + 1)).derivative =
      C ((n + a + b + 2) / 2) * classical (a + 1) (b + 1) n := by
  have ha' : a + 1 ≠ 0 := by linarith
  have hA : affineVariable.derivative = C (-1 / 2) := by
    simp only [affineVariable, derivative_C_mul, derivative_sub, derivative_one, derivative_X,
      zero_sub]
    norm_num
  unfold classical
  rw [derivative_C_mul, derivative_comp, shiftedPolynomial_derivative ha, mul_comp, C_comp, hA]
  simp only [← mul_assoc, ← C_mul]
  congr 1
  congr 1
  field_simp
  linear_combination (n + a + b + 2) * endpointBinomial_succ a n

theorem classical_derivative_one_ratio {a b : ℝ} (ha : -1 < a) (n : ℕ) :
    (classical a b n).derivative.eval 1 / (classical a b n).eval 1 =
      (n : ℝ) * (n + a + b + 1) / (2 * (a + 1)) := by
  have hA : affineVariable.derivative = C (-1 / 2) := by
    simp only [affineVariable, derivative_C_mul, derivative_sub, derivative_one, derivative_X,
      zero_sub]
    norm_num
  have hb : endpointBinomial a n ≠ 0 := (endpointBinomial_pos ha n).ne'
  rw [classical_one, classical, derivative_C_mul, derivative_comp, hA]
  simp only [eval_mul, eval_C, eval_comp, affineVariable, eval_sub, eval_one, eval_X,
    sub_self, mul_zero, shiftedPolynomial_derivative_zero ha]
  field_simp

theorem classical_zero_iff {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) (x : ℝ) :
    (classical a b n).eval x = 0 ↔ ∃ i : Fin n, (nodes a b ha hb n).value i = x := by
  rw [classical_eval, mul_eq_zero, or_iff_right (endpointBinomial_pos ha n).ne']
  change (shiftedPolynomial a b n).IsRoot ((1 - x) / 2) ↔ _
  rw [← Polynomial.mem_roots (shiftedPolynomial_ne_zero ha hb n), ← shiftedRoots_multiset ha hb n]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
  · change 1 - 2 * shiftedRoots a b ha hb n i = x
    linarith
  · change 1 - 2 * shiftedRoots a b ha hb n i = x at hi
    linarith

end
end PersymmetricExtremals.Jacobi
