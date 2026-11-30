import PersymmetricExtremals.Operators.Jacobi.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic

/-! Cramer's rule for every diagonal entry of a Jacobi resolvent.
-/
namespace PersymmetricExtremals.Operators.JacobiData
noncomputable section
open Polynomial
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
variable (J : JacobiData)

/-- The splitting of `Fin n` into its first `s` indices and the remaining `n - s`.
-/
def splitIndex (n : ℕ) (s : Fin (n+1)) : Fin s.val ⊕ Fin (n-s.val) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- The identity `(splitIndex n s (Sum.inl i)).val = i.val`. -/
@[simp] theorem splitIndex_left (n : ℕ) (s : Fin (n+1)) (i : Fin s.val) :
    (splitIndex n s (Sum.inl i)).val = i.val := by simp [splitIndex]

/-- The identity `(splitIndex n s (Sum.inr i)).val = s.val+i.val`. -/
@[simp] theorem splitIndex_right (n : ℕ) (s : Fin (n+1)) (i : Fin (n-s.val)) :
    (splitIndex n s (Sum.inr i)).val = s.val+i.val := by simp [splitIndex]

/-- The identity `(s.succAbove (splitIndex n s (Sum.inl i))).val = i.val`. -/
@[simp] theorem skip_split_left (n : ℕ) (s : Fin (n+1)) (i : Fin s.val) :
    (s.succAbove (splitIndex n s (Sum.inl i))).val = i.val := by simp [Fin.succAbove, Fin.lt_def, i.isLt]

/-- The identity `(s.succAbove (splitIndex n s (Sum.inr i))).val = s.val+1+i.val`. -/
@[simp] theorem skip_split_right (n : ℕ) (s : Fin (n+1)) (i : Fin (n-s.val)) :
    (s.succAbove (splitIndex n s (Sum.inr i))).val = s.val+1+i.val := by
  simp [Fin.succAbove, Fin.lt_def, show ¬s.val+i.val < s.val by omega]
  omega

/-- The identity `(Matrix.scalar (Fin n) x-J.matrix a n) i j = if i = j then x-J.b (a+i.val) else
if i.val+1 = j.val then -Real.sqrt (J.aSq (a+j.val)) else if j.val+1 = i.val then -Real.sqrt
(J.aSq (a+i.val)) else 0`.
-/
theorem shifted_apply (a n : ℕ) (x : ℝ) (i j : Fin n) :
    (Matrix.scalar (Fin n) x-J.matrix a n) i j =
      if i = j then x-J.b (a+i.val)
      else if i.val+1 = j.val then -Real.sqrt (J.aSq (a+j.val))
      else if j.val+1 = i.val then -Real.sqrt (J.aSq (a+i.val)) else 0 := by
  simp only [Matrix.sub_apply, J.matrix_apply]
  by_cases hij : i = j
  · subst j
    simp [Matrix.scalar, Pi.algebraMap_def]
  · simp [Matrix.scalar, Pi.algebraMap_def, hij]
    split_ifs <;> simp

/-- Deleting a site disconnects its two adjacent principal blocks. -/
theorem shifted_minor_split (n : ℕ) (s : Fin (n+1)) (x : ℝ) :
    (Matrix.scalar (Fin (n+1)) x-J.matrix 0 (n+1)).submatrix
      (fun i => s.succAbove (splitIndex n s i)) (fun i => s.succAbove (splitIndex n s i)) =
      Matrix.fromBlocks (Matrix.scalar (Fin s.val) x-J.matrix 0 s.val) 0 0
        (Matrix.scalar (Fin (n-s.val)) x-J.matrix (s.val+1) (n-s.val)) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;>
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, J.shifted_apply, Fin.ext_iff,
      skip_split_left, skip_split_right, Nat.zero_add, Matrix.zero_apply]
  all_goals split_ifs <;> first | omega | rfl

/-- The identity `((Matrix.scalar (Fin (n+1)) x-J.matrix 0 (n+1)).submatrix s.succAbove
s.succAbove).det = (J.leading s.val).eval x*(J.block (s.val+1) (n-s.val)).eval x`.
-/
theorem shifted_minor_det (n : ℕ) (s : Fin (n+1)) (x : ℝ)
    (hsq : ∀ t, 0 ≤ J.aSq t) :
    ((Matrix.scalar (Fin (n+1)) x-J.matrix 0 (n+1)).submatrix s.succAbove s.succAbove).det =
      (J.leading s.val).eval x*(J.block (s.val+1) (n-s.val)).eval x := by
  have hd := Matrix.det_submatrix_equiv_self (splitIndex n s)
    ((Matrix.scalar (Fin (n+1)) x-J.matrix 0 (n+1)).submatrix s.succAbove s.succAbove)
  rw [Matrix.submatrix_submatrix] at hd
  simp only [Function.comp_def] at hd
  rw [J.shifted_minor_split n s x, Matrix.det_fromBlocks_zero₂₁] at hd
  rw [← Matrix.eval_charpoly, ← Matrix.eval_charpoly,
    ← J.block_eq_charpoly hsq, ← J.block_eq_charpoly hsq] at hd
  exact hd.symm

/-- Cramer's rule for every diagonal entry of a Jacobi resolvent.

The identity `(Matrix.scalar (Fin (n+1)) x-J.matrix 0 (n+1))⁻¹ s s = (J.leading s.val).eval
x*(J.block (s.val+1) (n-s.val)).eval x / (J.leading (n+1)).eval x`.
-/
theorem resolvent_diagonal (n : ℕ) (s : Fin (n+1)) (x : ℝ)
    (hsq : ∀ t, 0 ≤ J.aSq t) :
    (Matrix.scalar (Fin (n+1)) x-J.matrix 0 (n+1))⁻¹ s s =
      (J.leading s.val).eval x*(J.block (s.val+1) (n-s.val)).eval x /
        (J.leading (n+1)).eval x := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_succ_eq_det_submatrix,
    show s.val+s.val = 2*s.val by omega, pow_mul, neg_one_sq, one_pow, one_mul,
    J.shifted_minor_det n s x hsq, ← Matrix.eval_charpoly, ← J.block_eq_charpoly hsq]
  simp only [Ring.inverse_eq_inv, div_eq_mul_inv, JacobiData.leading]
  ring

end
end PersymmetricExtremals.Operators.JacobiData
