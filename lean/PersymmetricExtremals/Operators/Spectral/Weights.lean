import PersymmetricExtremals.Operators.Spectral.OperatorNorm
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! The first spectral measure represents polynomial moments.
Source: mathlib, Mathlib.LinearAlgebra.Matrix.Hermitian and matrix norm theory — finite real
spectral theorem and Euclidean/Frobenius norm comparison. The needed form is proved here.
-/
namespace PersymmetricExtremals.Operators.SpectralBasis
noncomputable section
open Polynomial
open scoped BigOperators Matrix
set_option backward.isDefEq.respectTransparency false
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {H : Matrix d d ℝ} (B : SpectralBasis H)

/-- The spectral weight `Q_sj²` of site `s` at eigenvalue `j`.

Source: mathlib, Mathlib.LinearAlgebra.Matrix.Hermitian and matrix norm theory — finite real
spectral theorem and Euclidean/Frobenius norm comparison.
-/
def weight (s j : d) : ℝ := (B.Q s j)^2

/-- The bound `0 ≤ B.weight s j`.

Source: mathlib, Mathlib.LinearAlgebra.Matrix.Hermitian and matrix norm theory — finite real
spectral theorem and Euclidean/Frobenius norm comparison.
-/
theorem weight_nonneg (s j : d) : 0 ≤ B.weight s j := sq_nonneg _

/-- The identity `∑ j, B.weight s j = 1`.

Source: mathlib, Mathlib.LinearAlgebra.Matrix.Hermitian and matrix norm theory — finite real
spectral theorem and Euclidean/Frobenius norm comparison.
-/
theorem weight_sum (s : d) : ∑ j, B.weight s j = 1 := by
  have he := congrArg (fun M : Matrix d d ℝ => M s s) B.mul_transpose
  simpa only [weight, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using he

/-- The identity `B.Q*Matrix.diagonal B.eigenvalues*B.Qᵀ = H`.

Source: mathlib, Mathlib.LinearAlgebra.Matrix.Hermitian and matrix norm theory — finite real
spectral theorem and Euclidean/Frobenius norm comparison.
-/
theorem reconstruct : B.Q*Matrix.diagonal B.eigenvalues*B.Qᵀ = H := by
  rw [← B.diagonalize]
  calc _ = (B.Q*B.Qᵀ)*H*(B.Q*B.Qᵀ) := by simp only [Matrix.mul_assoc]
       _ = H := by rw [B.mul_transpose]; simp

/-- The identity `H.charpoly = ∏ j, (X-C (B.eigenvalues j))`.

Source: mathlib, Mathlib.LinearAlgebra.Matrix.Hermitian and matrix norm theory — finite real
spectral theorem and Euclidean/Frobenius norm comparison.
-/
theorem charpoly_factor : H.charpoly = ∏ j, (X-C (B.eigenvalues j)) := by
  rw [← Matrix.charpoly_diagonal, ← B.diagonalize, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, B.mul_transpose, Matrix.one_mul]

/-- The derivative of the characteristic polynomial at a labelled eigenvalue.

The identity `H.charpoly.derivative.eval (B.eigenvalues j) = ∏ k ∈ Finset.univ.erase j,
(B.eigenvalues j-B.eigenvalues k)`.

Source: mathlib, Mathlib.LinearAlgebra.Matrix.Hermitian and matrix norm theory — finite real
spectral theorem and Euclidean/Frobenius norm comparison.
-/
theorem charpoly_derivative (j : d) : H.charpoly.derivative.eval (B.eigenvalues j) =
    ∏ k ∈ Finset.univ.erase j, (B.eigenvalues j-B.eigenvalues k) := by
  rw [B.charpoly_factor, ← Finset.mul_prod_erase Finset.univ (fun k => X-C (B.eigenvalues k))
    (Finset.mem_univ j), derivative_mul]
  simp [eval_prod]

/-- At a simple spectrum, the derivative of the characteristic polynomial does not vanish at any
eigenvalue.

Source: mathlib, Mathlib.LinearAlgebra.Matrix.Hermitian and matrix norm theory — finite real
spectral theorem and Euclidean/Frobenius norm comparison.
-/
theorem charpoly_derivative_ne (hi : Function.Injective B.eigenvalues) (j : d) :
    H.charpoly.derivative.eval (B.eigenvalues j) ≠ 0 := by
  rw [B.charpoly_derivative]
  exact Finset.prod_ne_zero_iff.mpr (fun k hk => sub_ne_zero.mpr
    (fun he => (Finset.mem_erase.mp hk).1 (hi he).symm))

/-- The identity `(Matrix.scalar d x-H).adjugate = B.Q * Matrix.diagonal (fun j => ∏ k ∈
Finset.univ.erase j, (x-B.eigenvalues k)) * B.Qᵀ`.

Source: mathlib, Mathlib.LinearAlgebra.Matrix.Hermitian and matrix norm theory — finite real
spectral theorem and Euclidean/Frobenius norm comparison.
-/
theorem adjugate_shift (x : ℝ) :
    (Matrix.scalar d x-H).adjugate =
      B.Q * Matrix.diagonal (fun j => ∏ k ∈ Finset.univ.erase j, (x-B.eigenvalues k)) * B.Qᵀ := by
  have hq : B.Q.adjugate = B.Q.det • B.Qᵀ := by
    have hh := congrArg (fun M : Matrix d d ℝ => M*B.Qᵀ) (Matrix.adjugate_mul B.Q)
    simpa only [Matrix.mul_assoc, B.mul_transpose, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul] using hh
  have hqt : B.Qᵀ.adjugate = B.Q.det • B.Q := by
    have hh := congrArg (fun M : Matrix d d ℝ => M*B.Q) (Matrix.adjugate_mul B.Qᵀ)
    simpa only [Matrix.mul_assoc, B.transpose_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.det_transpose] using hh
  have hd : B.Q.det*B.Q.det = 1 := by
    have hh := congrArg Matrix.det B.mul_transpose
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using hh
  have hs : Matrix.scalar d x-H =
      B.Q*Matrix.diagonal (fun j => x-B.eigenvalues j)*B.Qᵀ := by
    rw [show Matrix.diagonal (fun j => x-B.eigenvalues j) =
      Matrix.scalar d x-Matrix.diagonal B.eigenvalues by
        change Matrix.diagonal ((fun _ => x)-B.eigenvalues) =
          Matrix.diagonal (fun _ => x)-Matrix.diagonal B.eigenvalues
        exact (Matrix.diagonal_sub (fun _ => x) B.eigenvalues).symm]
    rw [Matrix.mul_sub, Matrix.sub_mul, B.reconstruct]
    simp [Matrix.scalar, Algebra.algebraMap_eq_smul_one,
      B.mul_transpose]
  rw [hs, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    Matrix.adjugate_diagonal, hq, hqt]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hd, one_smul, Matrix.mul_assoc]

/-- A spectral weight is the diagonal cofactor divided by the characteristic derivative.

The identity `(Matrix.scalar d (B.eigenvalues j)-H).adjugate s s = B.weight s
j*H.charpoly.derivative.eval (B.eigenvalues j)`.

Source: mathlib, Mathlib.LinearAlgebra.Matrix.Hermitian and matrix norm theory — finite real
spectral theorem and Euclidean/Frobenius norm comparison.
-/
theorem adjugate_eigenvalue_diagonal (_hi : Function.Injective B.eigenvalues) (s j : d) :
    (Matrix.scalar d (B.eigenvalues j)-H).adjugate s s =
      B.weight s j*H.charpoly.derivative.eval (B.eigenvalues j) := by
  rw [B.adjugate_shift, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [Finset.sum_eq_single j]
  · rw [B.charpoly_derivative]
    unfold weight
    ring
  · intro k _ hk
    have hz : (∏ t ∈ Finset.univ.erase k, (B.eigenvalues j-B.eigenvalues t)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ j⟩)
      simp
    rw [hz]
    ring
  · simp

end
end PersymmetricExtremals.Operators.SpectralBasis
