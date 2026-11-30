import PersymmetricExtremals.Finite.Fiber

/-! Reversal preserves canonical finite Jacobi coefficients, the characteristic
polynomial and the energy, for every terminal polynomial.
-/

namespace PersymmetricExtremals.Finite
noncomputable section
open PersymmetricExtremals.Operators PersymmetricExtremals.Chains Matrix
open scoped BigOperators

variable {N : ℕ}

/-- Reverse the finite chain and retain its canonical zero extension.
-/
def reverse (J : Jacobi N) : Jacobi N where
  data := {
    b := fun i => if i < N then J.data.b (N-1-i) else 0
    aSq := fun i => if 0 < i ∧ i < N then J.data.aSq (N-i) else 0 }
  coupling_nonneg i := by
    dsimp
    split_ifs
    · exact J.coupling_nonneg _
    · exact le_rfl
  coupling_zero := by simp
  diagonal_tail i hi := by simp [not_lt.mpr hi]
  coupling_tail i hi := by simp [not_lt.mpr hi]

theorem reverse_reverse (J : Jacobi N) : reverse (reverse J) = J := by
  apply Jacobi.ext
  refine congrArg₂ JacobiData.mk ?_ ?_
  · funext i
    change (if i < N then (if N-1-i < N then J.data.b (N-1-(N-1-i)) else 0) else 0) = _
    by_cases h : i < N
    · rw [ite_eq_left h, ite_eq_left (by omega), show N-1-(N-1-i) = i by omega]
    · rw [ite_eq_right h, J.diagonal_tail i (by omega)]
  · funext i
    change (if 0 < i ∧ i < N then
      (if 0 < N-i ∧ N-i < N then J.data.aSq (N-(N-i)) else 0) else 0) = _
    by_cases h : 0 < i ∧ i < N
    · rw [ite_eq_left h, ite_eq_left (by omega), show N-(N-i) = i by omega]
    · rw [ite_eq_right h]
      by_cases h0 : i = 0
      · rw [h0, J.coupling_zero]
      · rw [J.coupling_tail i (by omega)]

/-- The constructed reverse is simultaneous row and column reversal.
-/
theorem reverse_matrix (J : Jacobi N) :
    (reverse J).matrix = J.matrix.submatrix Fin.rev Fin.rev := by
  -- Compare the canonical reversed coefficients with the reversed continuant matrix entry by entry.
  calc
    (reverse J).matrix = (J.data.reversed N).matrix 0 N := by
      ext i j
      have hi := i.isLt
      have hj := j.isLt
      simp only [Jacobi.matrix, JacobiData.matrix_apply, reverse, Nat.zero_add]
      split_ifs <;> simp_all [JacobiData.reversed]
    _ = J.matrix.submatrix Fin.rev Fin.rev := by
      simpa only [Nat.sub_zero, Nat.sub_self, Jacobi.matrix]
        using J.data.reversed_matrix N 0 N (by omega)

/-- Reversal preserves the monic terminal polynomial.
-/
theorem reverse_charpoly (J : Jacobi N) : (reverse J).matrix.charpoly = J.matrix.charpoly := by
  rw [reverse_matrix]
  exact Matrix.charpoly_reindex Fin.revPerm J.matrix

/-- Positive internal couplings remain positive after reversal.
-/
theorem reverse_irreducible (J : Jacobi N) (hJ : J.Irreducible) : (reverse J).Irreducible := by
  intro i hi hiN
  change 0 < if 0 < i ∧ i < N then J.data.aSq (N-i) else 0
  rw [ite_eq_left ⟨hi, hiN⟩]
  exact hJ (N-i) (by omega) (by omega)

/-- Reversal acts in every monic fibre.
-/
theorem reverse_mem_fiber {J : Jacobi N} {p : Polynomial ℝ} (hJ : InFiber J p) :
    InFiber (reverse J) p :=
  ⟨reverse_irreducible J hJ.1, (reverse_charpoly J).trans hJ.2⟩

/-- Green matrices reverse with the same row and column permutation.
-/
theorem reverse_green (J : Jacobi N) :
    (reverse J).green = J.green.submatrix Fin.rev Fin.rev := by
  unfold Jacobi.green
  rw [reverse_matrix]
  have h : 1 - J.matrix.submatrix Fin.rev Fin.rev =
      (1-J.matrix).submatrix Fin.rev Fin.rev := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.one_apply, Fin.rev_injective.eq_iff]
  rw [h]
  exact Matrix.inv_submatrix_equiv _ Fin.revPerm Fin.revPerm

/-- Energy is invariant under reversal for every finite chain.
-/
theorem reverse_energy (J : Jacobi N) : (reverse J).energy = J.energy := by
  simp only [Jacobi.energy, reverse_green, Matrix.submatrix_apply]
  exact Equiv.sum_comp Fin.revPerm (fun i => J.green i i^2)

/-- A reversal-fixed matrix has a symmetric resolvent diagonal.
-/
theorem green_diagonal_symmetric (J : Jacobi N)
    (hJ : J.matrix.submatrix Fin.rev Fin.rev = J.matrix) (i : Fin N) :
    J.green i.rev i.rev = J.green i i := by
  have he : (reverse J).green = J.green := by
    unfold Jacobi.green
    rw [reverse_matrix, hJ]
  rw [reverse_green] at he
  exact congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A i i) he

end
end PersymmetricExtremals.Finite
