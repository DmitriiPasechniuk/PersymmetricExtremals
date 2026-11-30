import PersymmetricExtremals.Chains.Green.BlockLift
import PersymmetricExtremals.Chains.Green.LiftIndex

/-! The interlaced tridiagonal matrix is the odd/even block lift.
-/
namespace PersymmetricExtremals.Chains.Jacobi
noncomputable section
open PersymmetricExtremals.Operators Polynomial Matrix
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} (J : Jacobi N)

/-- Interlacing the diagonal and subdiagonal of the Cholesky factor. -/
def liftData : JacobiData where
  b _ := 0
  aSq n := if hn : n < 2*N then
    if n%2 = 1 then (J.choleskyDiagonal ⟨n/2,by omega⟩)^2
    else if 0 < n then (J.choleskyLower ⟨n/2,by omega⟩)^2 else 0
    else 0

/-- The centered Jacobi chain of size `2N` interlacing the Cholesky factor.
-/
def lift : Jacobi (2*N) where
  data := J.liftData
  coupling_nonneg n := by dsimp [liftData]; split_ifs <;> positivity
  coupling_zero := by simp [liftData]
  diagonal_tail _ _ := rfl
  coupling_tail n hn := by simp [liftData, not_lt.mpr hn]

/-- The identity `J.lift.data.aSq (2*i.val+1) = J.choleskyDiagonal i^2`. -/
theorem lift_odd_coupling (i : Fin N) :
    J.lift.data.aSq (2*i.val+1) = J.choleskyDiagonal i^2 := by
  have hn : 2*i.val+1 < 2*N := by omega
  simp [lift, liftData, hn, show (2*i.val+1)%2 = 1 by omega,
    show (2*i.val+1)/2 = i.val by omega]

/-- The identity `J.lift.data.aSq (2*i.val) = if 0 < i.val then J.choleskyLower i^2 else 0`. -/
theorem lift_even_coupling (i : Fin N) :
    J.lift.data.aSq (2*i.val) = if 0 < i.val then J.choleskyLower i^2 else 0 := by
  have hn : 2*i.val < 2*N := by omega
  simp [lift, liftData, hn, show (2*i.val)%2 = 0 by omega,
    show (2*i.val)/2 = i.val by omega]

/-- The interlaced tridiagonal matrix is the odd/even block lift.

The identity `J.lift.matrix.submatrix (Centering.interleave N) (Centering.interleave N) =
Centering.blockLift J.cholesky`.
-/
theorem lift_grouped_matrix :
    J.lift.matrix.submatrix (Centering.interleave N) (Centering.interleave N) =
      Centering.blockLift J.cholesky := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have ha : ¬2*i.val+1 = 2*j.val := by omega
      have hb : ¬2*j.val+1 = 2*i.val := by omega
      simp [Matrix.submatrix, matrix, JacobiData.matrix_apply, Centering.blockLift,
        Centering.interleave_left, ha, hb, lift, liftData]
    | inr j =>
      have he : Centering.interleave N (Sum.inl i) ≠ Centering.interleave N (Sum.inr j) :=
        (Centering.interleave N).injective.ne (by simp)
      simp only [Matrix.submatrix_apply, matrix, JacobiData.matrix_apply, Nat.zero_add,
        he, ite_false, Centering.interleave_left, Centering.interleave_right,
        Centering.blockLift, Matrix.fromBlocks_apply₁₂, cholesky, Bidiagonal.matrix]
      by_cases hij : i = j
      · subst j
        simp [J.lift_odd_coupling, Real.sqrt_sq, choleskyDiagonal]
      · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases hb : j.val+1 = i.val
        · have hc : 2*j.val+1+1 = 2*i.val := by omega
          have hi : 0 < i.val := by omega
          simp [hv, hc, hij, hb, J.lift_even_coupling, hi, Real.sqrt_sq, choleskyLower]
        · have hc : ¬2*j.val+1+1 = 2*i.val := by omega
          simp [hv, hc, hij, hb]
  | inr i =>
    cases j with
    | inl j =>
      have he : Centering.interleave N (Sum.inr i) ≠ Centering.interleave N (Sum.inl j) :=
        (Centering.interleave N).injective.ne (by simp)
      simp only [Matrix.submatrix_apply, matrix, JacobiData.matrix_apply, Nat.zero_add,
        he, ite_false, Centering.interleave_left, Centering.interleave_right,
        Centering.blockLift, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
        cholesky, Bidiagonal.matrix]
      by_cases hij : j = i
      · subst j
        have ha : ¬2*i.val+1+1 = 2*i.val := by omega
        simp [ha, J.lift_odd_coupling, Real.sqrt_sq, choleskyDiagonal]
      · have hv : j.val ≠ i.val := fun h => hij (Fin.ext h)
        by_cases hb : i.val+1 = j.val
        · have hc : 2*i.val+1+1 = 2*j.val := by omega
          have hj : 0 < j.val := by omega
          simp [hc, hij, hb, J.lift_even_coupling, hj, Real.sqrt_sq, choleskyLower]
        · have hc : ¬2*i.val+1+1 = 2*j.val := by omega
          simp [hv, hc, hij, hb]
    | inr j =>
      have ha : ¬2*i.val+1 = 2*j.val := by omega
      have hb : ¬2*j.val+1 = 2*i.val := by omega
      simp [Matrix.submatrix, matrix, JacobiData.matrix_apply, Centering.blockLift,
        Centering.interleave_right, ha, hb, lift, liftData]

/-- The lifted chain is centered. -/
theorem lift_centered (h : (1+J.matrix).PosDef) (hir : J.Irreducible) :
    J.lift.Centered := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro n hn hnN
  have hi : n/2 < N := by omega
  let i : Fin N := ⟨n/2,hi⟩
  by_cases ho : n%2 = 1
  · have he : n = 2*i.val+1 := by dsimp [i]; omega
    rw [he, J.lift_odd_coupling]
    exact sq_pos_of_pos (J.choleskyDiagonal_pos h i)
  · have he : n = 2*i.val := by dsimp [i]; omega
    have hi0 : 0 < i.val := by dsimp [i]; omega
    rw [he, J.lift_even_coupling, ite_eq_left hi0]
    exact sq_pos_of_pos (J.choleskyLower_pos h hir i hi0)

end
end PersymmetricExtremals.Chains.Jacobi
