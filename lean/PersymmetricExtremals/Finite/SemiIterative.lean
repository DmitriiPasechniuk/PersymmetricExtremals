import PersymmetricExtremals.Finite.Article
import PersymmetricExtremals.Finite.SemiIterativePolynomials
import PersymmetricExtremals.Finite.Recurrence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

namespace PersymmetricExtremals

open Operators Polynomial Polynomial.Chebyshev
noncomputable section

private theorem chebyshev_parameter : (-1 : ℝ) < -1/2 := by norm_num

/-- The semi-iterative matrix is the classical-orthogonal Jacobi matrix at both parameters `-1/2`. -/
def semiIterative (n : ℕ) : closedFiber (-1/2) chebyshev_parameter n :=
  ⟨Jacobi.standardChain _ _ chebyshev_parameter chebyshev_parameter n,
    Jacobi.standardChain_charpoly chebyshev_parameter chebyshev_parameter n⟩

private theorem forward_chebyshev (i : ℕ) :
    Jacobi.standardForward (-1 / 2) (-1 / 2) i = if i = 0 then 1 else 1 / 2 := by
  unfold Jacobi.standardForward
  split_ifs with hi
  · norm_num
  · have h : (0 : ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero hi
    apply (div_eq_iff (mul_pos (by linarith) (by linarith)).ne').mpr
    ring

private theorem backward_chebyshev (i : ℕ) :
    Jacobi.standardBackward (-1 / 2) (-1 / 2) i = if i = 0 then 0 else 1 / 2 := by
  unfold Jacobi.standardBackward
  split_ifs with hi
  · rfl
  · have h : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    apply (div_eq_iff (mul_pos (by linarith) (by linarith)).ne').mpr
    ring

theorem semiIterative_diagonal {n i : ℕ} (hi : i < n) :
    (semiIterative n).val.data.b i = 0 := by
  change (Jacobi.standardChain _ _ chebyshev_parameter chebyshev_parameter n).data.b i = _
  rw [Jacobi.standardChain_diagonal chebyshev_parameter chebyshev_parameter hi,
    forward_chebyshev, backward_chebyshev]
  split_ifs <;> norm_num

theorem semiIterative_couplingSq {n i : ℕ} (hi : 0 < i) (hin : i < n) :
    (semiIterative n).val.data.aSq i = if i = 1 then 1 / 2 else 1 / 4 := by
  change (Jacobi.standardChain _ _ chebyshev_parameter chebyshev_parameter n).data.aSq i = _
  rw [Jacobi.standardChain_coupling chebyshev_parameter chebyshev_parameter hi hin,
    forward_chebyshev, backward_chebyshev]
  simp only [Nat.ne_of_gt hi, ite_false]
  by_cases h : i = 1
  · subst i
    norm_num
  · norm_num [h, show i - 1 ≠ 0 by omega]

theorem semiIterative_block (n a k : ℕ) (h : a + k ≤ n) :
    (semiIterative n).val.data.block a k = Prefix.jacobiData.block a k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [JacobiData.block, semiIterative_diagonal (show a < n by omega)]
  | more k ih₀ ih₁ =>
    rw [JacobiData.block, JacobiData.block, ih₀ (by omega), ih₁ (by omega),
      semiIterative_diagonal (show a + k + 1 < n by omega),
      semiIterative_couplingSq (by omega) (show a + k + 1 < n by omega)]
    simp [Prefix.jacobiData]

theorem semiIterative_charpoly (n : ℕ) :
    (semiIterative (n + 1)).val.matrix.charpoly = C ((1 / 2 : ℝ)^n) * T ℝ (n + 1) := by
  rw [Chains.Jacobi.matrix, ← JacobiData.block_eq_charpoly _ (semiIterative (n + 1)).val.coupling_nonneg,
    semiIterative_block _ _ _ (by omega)]
  exact Prefix.jacobi_leading n

theorem closedFiber_chebyshev_transfer {A : Type*} [Ring A] [Algebra ℝ A] {n : ℕ}
    (J : closedFiber (-1/2) chebyshev_parameter (n + 1)) (X : A) :
    chainTransfer J.val.data (fun _ => X) (n + 1) =
      ((1 / 2 : ℝ)^n) • aeval X (T ℝ (n + 1)) := by
  have h := J.property.trans (semiIterative (n + 1)).property.symm
  rw [semiIterative_charpoly] at h
  rw [chainTransfer_constant]
  rw [Chains.Jacobi.matrix, ← JacobiData.block_eq_charpoly _ J.val.coupling_nonneg] at h
  rw [JacobiData.leading, h, map_mul, Polynomial.aeval_C, Algebra.smul_def]

theorem semiIterative_green_diagonal (n : ℕ) (i : Fin (n + 1)) :
    (semiIterative (n + 1)).val.green i i =
      if i.val = 0 then (n : ℝ) + 1 else 2 * ((n : ℝ) + 1 - i.val) := by
  let J := (semiIterative (n + 1)).val
  change (1 - J.matrix)⁻¹ i i = _
  rw [show (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = Matrix.scalar _ 1 by simp]
  rw [Chains.Jacobi.matrix, JacobiData.resolvent_diagonal _ n i 1 J.coupling_nonneg]
  simp only [JacobiData.leading]
  rw [semiIterative_block _ _ _ (by omega), semiIterative_block _ _ _ (by omega),
    semiIterative_block _ _ _ (by omega)]
  rw [show Prefix.jacobiData.block 0 (n + 1) = Prefix.jacobiData.leading (n + 1) from rfl,
    Prefix.jacobi_leading, Prefix.jacobi_interior (i.val + 1) _ (by omega)]
  simp only [eval_mul, eval_C, T_eval_one, U_eval_one, mul_one, Int.cast_natCast]
  by_cases hi : i.val = 0
  · simp [hi, JacobiData.block]
    field_simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi
    simp only [ite_eq_right hi]
    rw [hm, show Prefix.jacobiData.block 0 (m + 1) = Prefix.jacobiData.leading (m + 1) from rfl,
      Prefix.jacobi_leading, eval_mul, eval_C, T_eval_one, mul_one, ← mul_assoc, ← pow_add]
    have hmn : m + (n - (m + 1)) + 1 = n := by omega
    have hpow : (1/2 : ℝ) ^ (m + (n - (m + 1))) = 2 * (1/2 : ℝ)^n := by
      calc
        _ = 2 * ((1 / 2 : ℝ) ^ (m + (n - (m + 1))) * (1 / 2)) := by ring
        _ = _ := by rw [← pow_succ, hmn]
    have hiN := i.isLt
    rw [hpow, Nat.cast_sub (by omega), Nat.cast_succ]
    field_simp
    ring

theorem semiIterative_spectrum (n : ℕ) :
    spectrum ℝ (semiIterative (n + 1)).val.matrix =
      Set.range (fun i : Fin (n + 1) => Real.cos ((2 * (i.val : ℝ) + 1) * Real.pi / (2 * (n + 1)))) := by
  ext x
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, semiIterative_charpoly]
  rw [← Polynomial.mem_roots (mul_ne_zero (C_ne_zero.mpr (by positivity))
    (fun h => by
      have := T_eval_one ℝ ((n : ℤ) + 1)
      rw [h, eval_zero] at this
      norm_num at this))]
  rw [roots_C_mul _ (by positivity)]
  have hr := roots_T_real (n + 1)
  push_cast at hr
  rw [hr]
  simp only [Finset.mem_val, Finset.mem_image, Finset.mem_range, Set.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    push_cast
    ring_nf
  · rintro ⟨i, rfl⟩
    refine ⟨i.val, i.isLt, ?_⟩
    ring_nf

private theorem sum_squares (n : ℕ) :
    ∑ i : Fin n, ((i.val : ℝ) + 1)^2 = (n : ℝ) * (n + 1) * (2*n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

theorem semiIterative_energy (n : ℕ) :
    (semiIterative (n + 1)).val.energy =
      ((n : ℝ) + 1)^2 + 2 / 3 * (n + 1) * n * (2*n + 1) := by
  rw [Chains.Jacobi.energy]
  simp_rw [semiIterative_green_diagonal]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false, Nat.cast_succ]
  have h : ∑ i : Fin n, (2 * ((n : ℝ) + 1 - (i.val + 1)))^2 =
      4 * (∑ i : Fin n, ((i.val : ℝ) + 1)^2) := by
    rw [Finset.mul_sum, ← Equiv.sum_comp Fin.revPerm (fun i : Fin n => 4 * ((i.val : ℝ) + 1)^2)]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (n : ℝ) = i.val + (i.rev.val : ℝ) + 1 := by
      exact_mod_cast (show n = i.val + i.rev.val + 1 by
        rw [Fin.val_rev]
        have := i.isLt
        omega)
    change (2 * ((n : ℝ) + 1 - (i.val + 1)))^2 = 4 * ((i.rev.val : ℝ) + 1)^2
    rw [hi]
    ring
  rw [h, sum_squares]
  ring

end
end PersymmetricExtremals
