import PersymmetricExtremals.Finite.CosineModel
import PersymmetricExtremals.Finite.GroundPolynomial
import Mathlib.LinearAlgebra.Matrix.Rank

namespace PersymmetricExtremals.Finite.CosineModel

open Chains Matrix Polynomial
open scoped BigOperators

noncomputable section
variable {n : ℕ} {γ d : ℝ}

/-- The left coefficient of row `m` of the rectangular bidiagonal matrix. -/
def left (n : ℕ) (γ d : ℝ) (m : ℕ) : ℝ := Real.sqrt (B n γ d m / 2)

/-- The absolute value of the right coefficient of row `m`. -/
def right (n : ℕ) (γ d : ℝ) (m : ℕ) : ℝ := Real.sqrt (C n γ d (m+1) / 2)

def difference (n : ℕ) (γ d : ℝ) : Matrix (Fin n) (Fin (n+1)) ℝ := fun i j =>
  (if i.val = j.val then left n γ d i else 0) -
    (if i.val + 1 = j.val then right n γ d i else 0)

theorem difference_left (m : Fin n) :
    difference n γ d m m.castSucc = Real.sqrt (B n γ d m / 2) := by
  simp [difference, left]

theorem difference_right (m : Fin n) :
    difference n γ d m m.succ = -Real.sqrt (C n γ d (m+1) / 2) := by
  simp [difference, right]

theorem difference_zero (i : Fin n) (j : Fin (n+1))
    (h₀ : i.val ≠ j.val) (h₁ : i.val+1 ≠ j.val) :
    difference n γ d i j = 0 := by simp [difference, h₀, h₁]

theorem difference_rank (hγ : 0 < γ) (hd : 0 < d) :
    (difference n γ d).rank = n := by
  let A := (difference n γ d).submatrix id Fin.castSucc
  have hA : A.IsUpperTriangular := by
    intro i j hji
    apply difference_zero <;> change j.val < i.val at hji <;> simp only [id_eq, Fin.val_castSucc] <;>
      omega
  have hA' : A.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hA]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    change difference n γ d i i.castSucc ≠ 0
    rw [difference_left]
    exact (Real.sqrt_pos.mpr (by positivity [B_pos hγ hd i.isLt])).ne'
  have hr := Matrix.rank_submatrix_le (difference n γ d) id Fin.castSucc
  change A.rank ≤ (difference n γ d).rank at hr
  rw [Matrix.rank_of_det_ne_zero hA', Fintype.card_fin] at hr
  exact le_antisymm (Matrix.rank_le_height _) hr

private theorem sum_value {k : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, if i.val = k then f i else 0) =
      if hk : k < n then f ⟨k, hk⟩ else 0 := by
  by_cases hk : k < n
  · simp only [dite_eq_left hk]
    let j : Fin n := ⟨k, hk⟩
    have h (i : Fin n) : i.val = k ↔ i = j :=
      ⟨fun h => Fin.ext h, fun hi => congrArg Fin.val hi⟩
    simp [h]
    rfl
  · simp only [dite_eq_right hk]
    apply Finset.sum_eq_zero
    intro i _
    simp [show i.val ≠ k by omega]

theorem difference_mul {ι : Type*} (A : Matrix (Fin (n+1)) ι ℝ) (i : Fin n) (j : ι) :
    (difference n γ d * A) i j =
      left n γ d i * A i.castSucc j - right n γ d i * A i.succ j := by
  have h₀ (k : Fin (n+1)) : i.val = k.val ↔ k = i.castSucc := by
    rw [Fin.ext_iff, Fin.val_castSucc, eq_comm]
  have h₁ (k : Fin (n+1)) : i.val+1 = k.val ↔ k = i.succ := by
    rw [Fin.ext_iff, Fin.val_succ, eq_comm]
  simp [Matrix.mul_apply, difference, h₀, h₁, sub_mul, ite_mul, Finset.sum_sub_distrib]

theorem difference_mulVec (u : Fin (n+1) → ℝ) (i : Fin n) :
    (difference n γ d *ᵥ u) i =
      left n γ d i * u i.castSucc - right n γ d i * u i.succ := by
  exact difference_mul (fun j (_ : Unit) => u j) i ()

private theorem difference_transpose_mul {ι : Type*} (A : Matrix (Fin n) ι ℝ)
    (i : Fin (n+1)) (j : ι) :
    ((difference n γ d)ᵀ * A) i j =
      (if hi : i.val < n then left n γ d i * A ⟨i.val, hi⟩ j else 0) -
      (if hi : 0 < i.val then right n γ d (i.val-1) * A ⟨i.val-1, by omega⟩ j else 0) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, difference, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, sum_value]
  congr 1
  by_cases hi : 0 < i.val
  · simp only [dite_eq_left hi]
    have h (k : Fin n) : k.val + 1 = i.val ↔ k.val = i.val-1 := by omega
    simp only [h, sum_value, dite_eq_left (show i.val-1 < n by omega)]
  · simp only [dite_eq_right hi]
    apply Finset.sum_eq_zero
    intro k _
    simp [show k.val+1 ≠ i.val by omega]

theorem left_sq (hγ : 0 < γ) (hd : 0 < d) {i : ℕ} (hi : i < n) :
    left n γ d i * left n γ d i = B n γ d i / 2 :=
  Real.mul_self_sqrt (by positivity [B_pos hγ hd hi])

theorem right_sq (hγ : 0 < γ) (hd : 0 < d) {i : ℕ} (hi : i < n) :
    right n γ d i * right n γ d i = C n γ d (i+1) / 2 :=
  Real.mul_self_sqrt (by positivity [C_pos hγ hd (m := i+1) (by omega) hi])

theorem left_mul_right (hγ : 0 < γ) (hd : 0 < d) {i : ℕ} (hi : i < n) :
    left n γ d i * right n γ d i =
      Real.sqrt (B n γ d i * C n γ d (i+1)) / 2 := by
  have hB := (B_pos hγ hd hi).le
  have hC := (C_pos hγ hd (m := i+1) (by omega) hi).le
  rw [left, right, ← Real.sqrt_mul (show 0 ≤ B n γ d i / 2 by positivity)]
  rw [show B n γ d i / 2 * (C n γ d (i+1) / 2) =
    (B n γ d i * C n γ d (i+1)) / 4 by ring, Real.sqrt_div (mul_nonneg hB hC)]
  norm_num

private theorem transpose_mul_diagonal (hγ : 0 < γ) (hd : 0 < d) (i : Fin (n+1)) :
    ((difference n γ d)ᵀ * difference n γ d) i i =
      (B n γ d i + C n γ d i) / 2 := by
  rw [difference_transpose_mul]
  have hleft :
      (if hi : i.val < n then left n γ d i * difference n γ d ⟨i.val, hi⟩ i else 0) =
        B n γ d i / 2 := by
    split_ifs with h
    · let m : Fin n := ⟨i.val, h⟩
      have hdif : difference n γ d m i = Real.sqrt (B n γ d m / 2) := by
        have hm : i = m.castSucc := Fin.ext rfl
        rw [hm, difference_left]
      rw [hdif]
      exact left_sq hγ hd h
    · rw [show i.val = n by omega, B_last hγ hd, zero_div]
  have hright :
      (if hi : 0 < i.val then right n γ d (i.val-1) * difference n γ d
        ⟨i.val-1, by omega⟩ i else 0) = - (C n γ d i / 2) := by
    split_ifs with h
    · let m : Fin n := ⟨i.val-1, by omega⟩
      have hm : m.succ = i := Fin.ext (by simp [m]; omega)
      have hdif : difference n γ d m i = -Real.sqrt (C n γ d (m+1) / 2) := by
        nth_rw 1 [← hm]
        exact difference_right _
      rw [hdif, mul_neg, neg_inj]
      have he : m.val+1 = i.val := congrArg Fin.val hm
      rw [← he]
      exact right_sq hγ hd m.isLt
    · simp [show i.val = 0 by omega]
  rw [hleft, hright]
  ring

private theorem transpose_mul_upper (hγ : 0 < γ) (hd : 0 < d) (i : Fin n) :
    ((difference n γ d)ᵀ * difference n γ d) i.castSucc i.succ =
      -(Real.sqrt (B n γ d i * C n γ d (i+1)) / 2) := by
  rw [difference_transpose_mul]
  simp only [Fin.val_castSucc, dite_eq_left i.isLt, difference_right, mul_neg]
  have hz :
      (if hi : 0 < i.val then right n γ d (i.val-1) *
        difference n γ d ⟨i.val-1, by omega⟩ i.succ else 0) = 0 := by
    split_ifs with hi
    · rw [difference_zero _ _ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega), mul_zero]
    · rfl
  rw [hz, sub_zero]
  exact congrArg Neg.neg (left_mul_right hγ hd i.isLt)

private theorem transpose_mul_zero (i j : Fin (n+1))
    (h : i.val+1 < j.val ∨ j.val+1 < i.val) :
    ((difference n γ d)ᵀ * difference n γ d) i j = 0 := by
  rw [difference_transpose_mul]
  split_ifs <;> (try simp only [difference]) <;>
    (try split_ifs) <;> simp_all <;> omega

theorem tridiagonal_ext {A E : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hA : A.IsSymm) (hE : E.IsSymm) (hdiag : ∀ i, A i i = E i i)
    (hup : ∀ i : Fin n, A i.castSucc i.succ = E i.castSucc i.succ)
    (hfar : ∀ i j : Fin (n+1), i.val+1 < j.val ∨ j.val+1 < i.val → A i j = E i j) :
    A = E := by
  ext i j
  by_cases h : i = j
  · subst j
    exact hdiag i
  by_cases h₁ : i.val + 1 = j.val
  · let k : Fin n := ⟨i.val, by omega⟩
    have hk : k.castSucc = i := Fin.ext rfl
    have hj : k.succ = j := Fin.ext h₁
    rw [← hk, ← hj]
    exact hup _
  by_cases h₂ : j.val + 1 = i.val
  · rw [hA.apply j i, hE.apply j i]
    let k : Fin n := ⟨j.val, by omega⟩
    rw [← show k.castSucc = j from Fin.ext rfl, ← show k.succ = i from Fin.ext h₂]
    exact hup _
  have hne : i.val ≠ j.val := fun he => h (Fin.ext he)
  exact hfar i j (by omega)

/-- The tall Gram matrix is the top spectral parameter minus the printed chain. -/
theorem transpose_mul (hγ : 0 < γ) (hd : 0 < d) :
    (difference n γ d)ᵀ * difference n γ d =
      Matrix.scalar (Fin (n+1)) (topNode n γ d) - (model n γ d hγ hd).matrix := by
  apply tridiagonal_ext
  · show ((difference n γ d)ᵀ * difference n γ d)ᵀ = _
    simp
  · show (Matrix.scalar (Fin (n+1)) (topNode n γ d) - (model n γ d hγ hd).matrix)ᵀ = _
    rw [Matrix.transpose_sub, (model n γ d hγ hd).matrix_isHermitian.isSymm.eq]
    simp [Matrix.scalar_apply]
  · intro i
    rw [transpose_mul_diagonal hγ hd, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, model_diagonal hγ hd]
    ring
  · intro i
    rw [transpose_mul_upper hγ hd, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_ne _ (by intro h; have hp := congrArg Fin.val h; simp at hp), zero_sub,
      model_upper hγ hd]
  · intro i j h
    have hne : i ≠ j := by intro he; subst j; omega
    have h₁ : i.val+1 ≠ j.val := by omega
    have h₂ : j.val+1 ≠ i.val := by omega
    rw [transpose_mul_zero i j h, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_ne _ hne, Jacobi.matrix,
      Operators.JacobiData.matrix_apply]
    simp [hne, h₁, h₂]

end
end PersymmetricExtremals.Finite.CosineModel
