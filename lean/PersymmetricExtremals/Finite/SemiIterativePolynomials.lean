import PersymmetricExtremals.Operators.Jacobi.Prefix
import Mathlib.Tactic

namespace PersymmetricExtremals.Operators.Prefix

open Polynomial Polynomial.Chebyshev
noncomputable section

/-- The identity `jacobiData.aSq s = 1 / 4`. -/
theorem jacobiData_aSq (s : ℕ) (hs : 2 ≤ s) : jacobiData.aSq s = 1 / 4 := by simp [jacobiData, show s ≠ 0 by omega, show s ≠ 1 by omega]

/-- The identity `jacobiData.leading (n + 1) = C ((1 / 2 : ℝ) ^ n) * T ℝ (n + 1)`. -/
theorem jacobi_leading (n : ℕ) :
    jacobiData.leading (n + 1) = C ((1 / 2 : ℝ) ^ n) * T ℝ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [JacobiData.leading, JacobiData.block, jacobiData]
  | one =>
    apply Polynomial.funext
    intro x
    simp [JacobiData.leading, JacobiData.block, jacobiData, T_two]
    ring_nf
  | more n ih0 ih1 =>
    have hr : jacobiData.leading (n + 3) = X * jacobiData.leading (n + 2) -
        C (1 / 4) * jacobiData.leading (n + 1) := by
      simp [JacobiData.leading, JacobiData.block, jacobiData_aSq]
    rw [hr, ih1, ih0]
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [show (n : ℤ) + 2 + 1 = ((n : ℤ) + 1) + 2 by omega, T_add_two]
    apply Polynomial.funext
    intro x
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_ofNat, pow_succ]
    ring_nf

/-- Every block strictly to the right of the first site is a scaled U polynomial.

The identity `jacobiData.block a n = C ((1 / 2 : ℝ) ^ n) * U ℝ n`.
-/
theorem jacobi_interior (a n : ℕ) (ha : 1 ≤ a) :
    jacobiData.block a n = C ((1 / 2 : ℝ) ^ n) * U ℝ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [JacobiData.block]
  | one =>
    apply Polynomial.funext
    intro x
    simp [JacobiData.block, jacobiData, U_one]
  | more n ih0 ih1 =>
    rw [JacobiData.block]
    simp only [jacobiData_aSq (a + n + 1) (by omega)]
    change (X - C 0) * jacobiData.block a (n + 1) - C (1 / 4) * jacobiData.block a n = _
    rw [ih1, ih0]
    simp only [Nat.cast_add, Nat.cast_ofNat, U_add_two]
    apply Polynomial.funext
    intro x
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_ofNat, pow_succ]
    ring_nf

end
end PersymmetricExtremals.Operators.Prefix
