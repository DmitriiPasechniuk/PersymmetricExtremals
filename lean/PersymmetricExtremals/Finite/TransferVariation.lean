import PersymmetricExtremals.Finite.Recurrence

namespace PersymmetricExtremals

open Operators Polynomial
open scoped BigOperators Matrix.Norms.Operator

noncomputable section

/-- The first-order change of the ordered recurrence when each input changes by `t • A i`. -/
def chainVariation {A : Type*} [Ring A] [Algebra ℝ A]
    (J : JacobiData) (X : A) (D : ℕ → A) : ℕ → A
  | 0 => 0
  | 1 => D 0
  | n + 2 => D (n + 1) * chainTransfer J (fun _ => X) (n + 1) +
      (X - algebraMap ℝ A (J.b (n + 1))) * chainVariation J X D (n + 1) -
      algebraMap ℝ A (J.aSq (n + 1)) * chainVariation J X D n

theorem chainTransfer_hasDerivAt {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (J : JacobiData) (X : A) (D : ℕ → A) (n : ℕ) :
    HasDerivAt (fun δ : ℝ => chainTransfer J (fun i => X + δ • D i) n)
      (chainVariation J X D n) 0 := by
  have h (i : ℕ) (b : ℝ) : HasDerivAt (fun δ : ℝ => X + δ • D i - algebraMap ℝ A b) (D i) 0 := by
    simpa using ((hasDerivAt_const (x := (0 : ℝ)) X).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (D i))).sub_const (algebraMap ℝ A b)
  induction n using Nat.twoStepInduction with
  | zero => exact hasDerivAt_const _ _
  | one => exact h 0 (J.b 0)
  | more n ih₀ ih₁ =>
    simpa only [chainTransfer, chainVariation, Pi.mul_def, Pi.sub_def, zero_smul, add_zero] using
      ((h (n + 1) (J.b (n + 1))).mul ih₁).sub
        (ih₀.const_mul (algebraMap ℝ A (J.aSq (n + 1))))

/-- The sensitivity coefficients of the scalar continuant are the products of the two
contiguous continuants that remain after removing the perturbed vertex. -/
theorem chainVariation_scalar (J : JacobiData) (D : ℕ → ℝ) (n : ℕ) :
    chainVariation J 1 D n =
      ∑ i ∈ Finset.range n, D i * (J.leading i).eval 1 * (J.block (i + 1) (n - (i + 1))).eval 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chainVariation]
  | one => simp [chainVariation, JacobiData.leading, JacobiData.block]
  | more n ih₀ ih₁ =>
    simp only [chainVariation, Algebra.algebraMap_self, RingHom.id_apply]
    rw [ih₀, ih₁, chainTransfer_constant]
    rw [Finset.sum_range_succ (n := n)]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.sub_self, JacobiData.block, eval_one, mul_one, aeval_def,
      Algebra.algebraMap_self, eval₂_id]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← add_assoc, add_sub_right_comm, add_sub_assoc,
      ← Finset.sum_sub_distrib]
    have he (i : ℕ) (hi : i ∈ Finset.range n) :
        (1 - J.b (n + 1)) * (D i * (J.leading i).eval 1 * (J.block (i + 1) (n + 1 - (i + 1))).eval 1) -
          J.aSq (n + 1) * (D i * (J.leading i).eval 1 * (J.block (i + 1) (n - (i + 1))).eval 1)
        = D i * (J.leading i).eval 1 * (J.block (i + 1) (n + 2 - (i + 1))).eval 1 := by
      have hi' := Finset.mem_range.mp hi
      rw [show n + 2 - (i + 1) = (n - (i + 1)) + 2 by omega, JacobiData.block]
      rw [show i + 1 + (n - (i + 1)) + 1 = n + 1 by omega,
        show n - (i + 1) + 1 = n + 1 - (i + 1) by omega]
      simp only [eval_sub, eval_mul, eval_X, eval_C]
      ring
    rw [Finset.sum_congr rfl he]
    simp [JacobiData.block]
    ring

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal matrix element in the direction `v`. -/
def compress (v : ι → ℝ) (M : Matrix ι ι ℝ) : ℝ := v ⬝ᵥ (M *ᵥ v)

private theorem algebraMap_mulVec (a : ℝ) (v : ι → ℝ) :
    (algebraMap ℝ (Matrix ι ι ℝ) a) *ᵥ v = a • v := by
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec]

private theorem transfer_mulVec (J : JacobiData) (X : Matrix ι ι ℝ) (v : ι → ℝ)
    (hX : X *ᵥ v = v) (n : ℕ) :
    chainTransfer J (fun _ => X) n *ᵥ v = (J.leading n).eval 1 • v := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chainTransfer]
  | one =>
    simp only [chainTransfer, sub_mulVec, hX, algebraMap_mulVec, JacobiData.leading_one,
      eval_sub, eval_X, eval_C, sub_smul, one_smul]
  | more n ih₀ ih₁ =>
    rw [chainTransfer, sub_mulVec, ← mulVec_mulVec, ih₁, ← mulVec_mulVec, ih₀,
      JacobiData.leading_add_two]
    simp only [mulVec_smul, sub_mulVec, hX, algebraMap_mulVec, eval_sub,
      eval_mul, eval_X, eval_C, smul_sub, ← mul_smul, ← sub_smul]
    congr 1
    ring

theorem compress_one (v : ι → ℝ) (hv : v ⬝ᵥ v = 1) (a : ℝ) :
    compress v (a • (1 : Matrix ι ι ℝ)) = a := by
  simp [compress, smul_mulVec, dotProduct_smul, hv]

theorem chainTransfer_endpoint_value {n : ℕ} (J : Chains.Jacobi n)
    (X : Matrix ι ι ℝ) (v : ι → ℝ) (hv : X *ᵥ v = v) (hunit : v ⬝ᵥ v = 1) :
    compress v (chainTransfer J.data (fun _ => X) n) = (1 - J.matrix).det := by
  rw [compress, transfer_mulVec J.data X v hv, dotProduct_smul, hunit, smul_eq_mul, mul_one,
    JacobiData.leading, J.data.block_eq_charpoly J.coupling_nonneg, eval_charpoly,
    ← Chains.Jacobi.matrix]
  simp

theorem compress_powers (X : Matrix ι ι ℝ) (hX : X.IsHermitian)
    (v : ι → ℝ) (hv : X *ᵥ v = v) (A : Matrix ι ι ℝ) (l r : ℕ) :
    compress v (X^l * A * X^r) = compress v A := by
  have hpow (k : ℕ) : X ^ k *ᵥ v = v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, hv, ih]
  have hXt : X.transpose = X := by simpa only [conjTranspose_eq_transpose_of_trivial] using hX.eq
  have hleft (w : ι → ℝ) : v ⬝ᵥ (X^l *ᵥ w) = v ⬝ᵥ w := by
    have hsym : (X^l)ᵀ = X^l := by rw [transpose_pow, hXt]
    nth_rw 1 [← hsym]
    rw [dotProduct_transpose_mulVec, hpow, dotProduct_comm]
  rw [compress, ← mulVec_mulVec, ← mulVec_mulVec, hpow, hleft, compress]

private theorem compress_transferVariation (J : JacobiData) (X : Matrix ι ι ℝ) (v : ι → ℝ)
    (hX : X.IsHermitian) (hv : X *ᵥ v = v) (D : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    compress v (chainVariation J X D n) = chainVariation J 1 (fun i => compress v (D i)) n := by
  have hXt : X.transpose = X := by simpa only [conjTranspose_eq_transpose_of_trivial] using hX.eq
  have hleft (w : ι → ℝ) : v ⬝ᵥ (X *ᵥ w) = v ⬝ᵥ w := by
    nth_rw 1 [← hXt]
    rw [dotProduct_transpose_mulVec, hv, dotProduct_comm]
  induction n using Nat.twoStepInduction with
  | zero => simp [compress, chainVariation]
  | one => rfl
  | more n ih₀ ih₁ =>
    rw [chainVariation, chainVariation]
    simp only [compress, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add] at ih₀ ih₁ ⊢
    simp only [← mulVec_mulVec, sub_mulVec, algebraMap_mulVec,
      transfer_mulVec J X v hv, mulVec_smul, dotProduct_smul, dotProduct_sub, smul_eq_mul, hleft]
    rw [ih₀, ih₁, chainTransfer_constant]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, aeval_def, eval₂_id]
    ring

/-- First-order response (1.7) for the Jacobi chain and a unit eigenvector at its endpoint. -/
theorem chainTransfer_endpoint_derivative {n : ℕ} (J : Chains.Jacobi (n + 1))
    (X : Matrix ι ι ℝ) (hX : X.IsHermitian) (v : ι → ℝ) (hv : X *ᵥ v = v)
    (D : ℕ → Matrix ι ι ℝ) (hd : (1 - J.matrix).det ≠ 0) :
    HasDerivAt (fun δ : ℝ => compress v (chainTransfer J.data (fun i => X + δ • D i) (n + 1)))
      ((1 - J.matrix).det * ∑ i : Fin (n + 1), J.green i i * compress v (D i.val)) 0 := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := compress v
      map_add' := by intro M N; simp [compress, add_mulVec, dotProduct_add]
      map_smul' := by intro c M; simp [compress, smul_mulVec, dotProduct_smul] }
  have h := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (chainTransfer_hasDerivAt J.data X D (n + 1))
  change HasDerivAt (fun δ : ℝ => compress v (chainTransfer J.data (fun i => X + δ • D i) (n + 1)))
    (compress v (chainVariation J.data X D (n + 1))) 0 at h
  convert h using 1
  rw [compress_transferVariation J.data X v hX hv, chainVariation_scalar, ← Fin.sum_univ_eq_sum_range,
    Finset.mul_sum]
  have hd' : (J.data.leading (n + 1)).eval 1 = (1 - J.matrix).det := by
    rw [JacobiData.leading, J.data.block_eq_charpoly J.coupling_nonneg, eval_charpoly,
      ← Chains.Jacobi.matrix]
    simp
  apply Finset.sum_congr rfl
  intro i _
  rw [Chains.Jacobi.green, Chains.Jacobi.matrix,
    show (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = Matrix.scalar _ 1 by simp,
    J.data.resolvent_diagonal n i 1 J.coupling_nonneg, hd']
  have he : n + 1 - (i.val + 1) = n - i.val := by omega
  rw [he, show Matrix.scalar (Fin (n + 1)) (1 : ℝ) = 1 by simp, ← Chains.Jacobi.matrix]
  field_simp

end
end PersymmetricExtremals
