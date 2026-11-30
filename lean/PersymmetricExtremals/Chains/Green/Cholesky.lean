import PersymmetricExtremals.Chains.Green.Bidiagonal
import PersymmetricExtremals.Chains.Green.Positivity

/-! Uniqueness of the factor, including its finite coefficient representation.
Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal matrices —
tridiagonal inverse factorization. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.Jacobi
noncomputable section
open PersymmetricExtremals.Operators Polynomial Real
open scoped BigOperators Matrix
variable {N : ℕ} (J : Jacobi N)

/-- The leading principal determinant of I+J.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
def positiveMinor (n : ℕ) : ℝ := (-1)^n*(J.data.leading n).eval (-1)

/-- The identity `J.positiveMinor n = (1+J.data.matrix 0 n).det`.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
theorem positiveMinor_eq_det (n : ℕ) :
    J.positiveMinor n = (1+J.data.matrix 0 n).det := by
  rw [positiveMinor, JacobiData.leading, J.data.block_eq_charpoly J.coupling_nonneg,
    Matrix.eval_charpoly]
  have hs : Matrix.scalar (Fin n) (-1:ℝ) = -1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.scalar, Matrix.diagonal, hij]
  rw [hs, show (-1-J.data.matrix 0 n) = -(1+J.data.matrix 0 n) by abel,
    Matrix.det_neg, Fintype.card_fin]
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- The identity `J.positiveMinor 0 = 1`.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
@[simp] theorem positiveMinor_zero : J.positiveMinor 0 = 1 := by simp [positiveMinor]
/-- The identity `J.positiveMinor 1 = 1+J.data.b 0`.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
theorem positiveMinor_one : J.positiveMinor 1 = 1+J.data.b 0 := by simp [positiveMinor]; ring

/-- The identity `J.positiveMinor (n+2) = (1+J.data.b (n+1))*J.positiveMinor (n+1) - J.data.aSq
(n+1)*J.positiveMinor n`.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
theorem positiveMinor_recurrence (n : ℕ) :
    J.positiveMinor (n+2) = (1+J.data.b (n+1))*J.positiveMinor (n+1) -
      J.data.aSq (n+1)*J.positiveMinor n := by
  rw [positiveMinor, J.data.leading_add_two]
  simp only [eval_sub, eval_mul, eval_C, eval_X, positiveMinor, pow_succ]
  ring

/-- The bound `0 < J.positiveMinor n`.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
theorem positiveMinor_pos (h : (1+J.matrix).PosDef) (n : ℕ) (hn : n ≤ N) :
    0 < J.positiveMinor n := by
  rw [J.positiveMinor_eq_det]
  let e : Fin n → Fin N := fun i => ⟨i.val,by omega⟩
  have hi : Function.Injective e := by
    intro i j he
    apply Fin.ext
    simpa [e] using congrArg Fin.val he
  have hp := h.submatrix hi
  have he : (1+J.matrix).submatrix e e = 1+J.data.matrix 0 n := by
    simp only [Matrix.submatrix_add, Pi.add_apply]
    rw [Matrix.submatrix_one e hi]
    change 1+(J.data.matrix 0 N).submatrix e e = _
    have hh : (J.data.matrix 0 N).submatrix e e = J.data.matrix 0 n := by
      simpa only [Nat.zero_add] using J.data.matrix_principal_block N 0 n (by omega)
    rw [hh]
  rw [he] at hp
  exact hp.det_pos

/-- The diagonal entries of the Cholesky factor of `(1 + J)/2`.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
def choleskyDiagonal (i : Fin N) : ℝ := sqrt (J.positiveMinor (i.val+1)/(2*J.positiveMinor i.val))
/-- The subdiagonal entries of the Cholesky factor of `(1 + J)/2`.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
def choleskyLower (i : Fin N) : ℝ :=
  sqrt (J.data.aSq i.val*J.positiveMinor (i.val-1)/(2*J.positiveMinor i.val))
/-- The lower bidiagonal Cholesky factor.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
def cholesky := Bidiagonal.matrix J.choleskyDiagonal J.choleskyLower

/-- The bound `0 < J.choleskyDiagonal i`.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
theorem choleskyDiagonal_pos (h : (1+J.matrix).PosDef) (i : Fin N) :
    0 < J.choleskyDiagonal i := sqrt_pos.mpr
  (div_pos (J.positiveMinor_pos h (i.val+1) (by omega))
    (mul_pos (by norm_num) (J.positiveMinor_pos h i.val (by omega))))

/-- The bound `0 < J.choleskyLower i`.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
theorem choleskyLower_pos (h : (1+J.matrix).PosDef) (hir : J.Irreducible)
    (i : Fin N) (hi : 0 < i.val) : 0 < J.choleskyLower i := sqrt_pos.mpr
  (div_pos (mul_pos (hir i.val hi i.isLt) (J.positiveMinor_pos h (i.val-1) (by omega)))
    (mul_pos (by norm_num) (J.positiveMinor_pos h i.val (by omega))))

/-- The identity `J.choleskyDiagonal i^2 = J.positiveMinor (i.val+1)/(2*J.positiveMinor i.val)`.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
theorem choleskyDiagonal_sq (h : (1+J.matrix).PosDef) (i : Fin N) :
    J.choleskyDiagonal i^2 = J.positiveMinor (i.val+1)/(2*J.positiveMinor i.val) :=
  sq_sqrt (div_pos (J.positiveMinor_pos h (i.val+1) (by omega))
    (mul_pos (by norm_num) (J.positiveMinor_pos h i.val (by omega)))).le

/-- The identity `J.choleskyLower i^2 = J.data.aSq i.val*J.positiveMinor
(i.val-1)/(2*J.positiveMinor i.val)`.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
theorem choleskyLower_sq (h : (1+J.matrix).PosDef) (i : Fin N) :
    J.choleskyLower i^2 =
      J.data.aSq i.val*J.positiveMinor (i.val-1)/(2*J.positiveMinor i.val) :=
  sq_sqrt (div_nonneg (mul_nonneg (J.coupling_nonneg i.val)
    (J.positiveMinor_pos h (i.val-1) (by omega)).le)
    (mul_pos (by norm_num) (J.positiveMinor_pos h i.val (by omega))).le)

/-- The identity `J.choleskyDiagonal i^2 + (if 0 < i.val then J.choleskyLower i^2 else 0) =
(1+J.data.b i.val)/2`.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
theorem cholesky_diagonal_identity (h : (1+J.matrix).PosDef) (i : Fin N) :
    J.choleskyDiagonal i^2 + (if 0 < i.val then J.choleskyLower i^2 else 0) =
      (1+J.data.b i.val)/2 := by
  rw [J.choleskyDiagonal_sq h i]
  by_cases hi : 0 < i.val
  · rw [ite_eq_left hi, J.choleskyLower_sq h i]
    have hr := J.positiveMinor_recurrence (i.val-1)
    rw [show i.val-1+2 = i.val+1 by omega, show i.val-1+1 = i.val by omega] at hr
    rw [hr]
    field_simp [(J.positiveMinor_pos h i.val (by omega)).ne']
    ring
  · have hi0 : i.val = 0 := by omega
    simp [hi0, J.positiveMinor_one]

/-- The identity `J.choleskyDiagonal i*J.choleskyLower j = sqrt (J.data.aSq j.val)/2`.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
theorem cholesky_offdiagonal_identity (h : (1+J.matrix).PosDef) (i j : Fin N)
    (hij : i.val+1 = j.val) : J.choleskyDiagonal i*J.choleskyLower j = sqrt (J.data.aSq j.val)/2 := by
  have hd := J.choleskyDiagonal_sq h i
  have hl := J.choleskyLower_sq h j
  have hj : j.val-1 = i.val := by omega
  rw [hj, ← hij] at hl
  have he : (J.choleskyDiagonal i*J.choleskyLower j)^2 = J.data.aSq j.val/4 := by
    rw [mul_pow, hd, hl]
    rw [← hij]
    field_simp [(J.positiveMinor_pos h i.val (by omega)).ne',
      (J.positiveMinor_pos h (i.val+1) (by omega)).ne']
    ring
  have hs := sq_sqrt (J.coupling_nonneg j.val)
  have hp : 0 ≤ J.choleskyDiagonal i*J.choleskyLower j :=
    mul_nonneg (J.choleskyDiagonal_pos h i).le (sqrt_nonneg _)
  have hq := sqrt_nonneg (J.data.aSq j.val)
  nlinarith

/-- The bidiagonal Cholesky factor, constructed from minors.

The identity `J.cholesky*J.choleskyᵀ = (1/2:ℝ) • (1+J.matrix)`.

Source: Meurant, A review on the inverse of symmetric tridiagonal and block tridiagonal
matrices — tridiagonal inverse factorization.
-/
theorem cholesky_factor (h : (1+J.matrix).PosDef) : J.cholesky*J.choleskyᵀ = (1/2:ℝ) • (1+J.matrix) := by
  ext i j
  rw [cholesky, Bidiagonal.mul_transpose_apply]
  simp only [Matrix.smul_apply, Matrix.add_apply, matrix, J.data.matrix_apply, Nat.zero_add,
    smul_eq_mul, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simpa [div_eq_mul_inv, mul_comm] using J.cholesky_diagonal_identity h i
  · simp only [hij, ite_false]
    by_cases ha : i.val+1 = j.val
    · simp only [ha, ite_true]
      rw [J.cholesky_offdiagonal_identity h i j ha]; ring
    · simp only [ha, ite_false]
      by_cases hb : j.val+1 = i.val
      · simp only [hb, ite_true]
        rw [mul_comm, J.cholesky_offdiagonal_identity h j i hb]; ring
      · simp [hb]

end
end PersymmetricExtremals.Chains.Jacobi
