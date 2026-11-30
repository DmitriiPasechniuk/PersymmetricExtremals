import PersymmetricExtremals.Finite.CosineAffine
import PersymmetricExtremals.Finite.NormalizedPolynomials

namespace PersymmetricExtremals.Finite.CosineModel

open Chains Operators Matrix Polynomial

noncomputable section
variable {n : ℕ} {γ d : ℝ}

/-- The sign change on alternating physical sites. -/
def alternating (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i => (-1 : ℝ)^i.val

private theorem alternating_sq (m : ℕ) : ((-1:ℝ)^m)^2=1 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  norm_num

private theorem alternating_adjacent (m : ℕ) : (-1:ℝ)^m*(-1:ℝ)^(m+1)= -1 := by
  rw [pow_succ,← mul_assoc,← pow_two,alternating_sq]
  ring

/-- Reflect the diagonal and preserve the positive links. -/
def reflected {N : ℕ} (J : Jacobi N) : Jacobi N := affine J (-1) 0

theorem reflected_matrix {N : ℕ} (J : Jacobi N) :
    (reflected J).matrix = -(alternating N * J.matrix * alternating N) := by
  ext i j
  have hi := i.isLt
  simp only [reflected, affine, Jacobi.matrix, JacobiData.matrix_apply, Nat.zero_add,
    alternating, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
    neg_one_sq, one_mul, add_zero, ite_eq_left hi]
  split_ifs with h₀ h₁ h₂
  · subst j
    rw [mul_right_comm, ← pow_two, alternating_sq]
    ring
  · rw [← h₁, mul_right_comm, alternating_adjacent]
    ring
  · rw [← h₂, mul_right_comm, mul_comm ((-1:ℝ)^(j.val+1)) ((-1:ℝ)^j.val), alternating_adjacent]
    ring
  · ring

private theorem reflected_entries {N : ℕ} (J : Jacobi N) (i j : Fin N) :
    (reflected J).matrix i j = if i = j then -J.matrix i j else J.matrix i j := by
  have hi := i.isLt
  simp only [reflected, affine, Jacobi.matrix, JacobiData.matrix_apply, Nat.zero_add,
    neg_one_sq, one_mul, add_zero, ite_eq_left hi]
  split_ifs <;> ring

private theorem reflected_symmetric {N : ℕ} {J : Jacobi N}
    (hJ : J.matrix.submatrix Fin.rev Fin.rev = J.matrix) :
    (reflected J).matrix.submatrix Fin.rev Fin.rev = (reflected J).matrix := by
  ext i j
  have h := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A i j) hJ
  change J.matrix i.rev j.rev = J.matrix i j at h
  simp only [Matrix.submatrix_apply, reflected_entries, Fin.rev_injective.eq_iff, h]

private theorem reflected_leading_eval {N : ℕ} (J : Jacobi N) (r : ℕ) (hr : r ≤ N) (x : ℝ) :
    ((reflected J).data.leading r).eval x = (-1 : ℝ)^r * (J.data.leading r).eval (-x) := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hrow : 0 < N := by omega
    simp only [JacobiData.leading_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      reflected, affine, ite_eq_left hrow, pow_one, add_zero]
    ring
  | more r h₀ h₁ =>
    have hrow : r+1 < N := by omega
    rw [JacobiData.leading_add_two, J.data.leading_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    rw [h₁ (by omega), h₀ (by omega)]
    simp only [reflected, affine, ite_eq_left hrow, pow_succ, add_zero]
    ring

private theorem reflected_spectrum {N : ℕ} (J : Jacobi N) (x : ℝ) :
    x ∈ spectrum ℝ (reflected J).matrix ↔ -x ∈ spectrum ℝ J.matrix := by
  have h := reflected_leading_eval J N le_rfl x
  simp only [JacobiData.leading, J.data.block_eq_charpoly J.coupling_nonneg,
    (reflected J).data.block_eq_charpoly (reflected J).coupling_nonneg] at h
  have hn : (-1 : ℝ)^N ≠ 0 := pow_ne_zero _ (by norm_num)
  simp [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Jacobi.matrix, h, hn]

theorem node_swap (hγ : 0 < γ) (hd : 0 < d) (k : Fin (n+1)) :
    node n d γ k = -node n γ d k.rev := by
  have hstep : step n d γ = step n γ d := by unfold step size; ring_nf
  have hk : k.val ≤ n := by omega
  have hval : k.rev.val = n-k.val := by simp [Fin.rev]
  unfold node
  rw [hstep, show (k.val+d)*step n γ d = Real.pi-(k.rev.val+γ)*step n γ d by
    rw [← size_mul_step (n := n) hγ hd, hval, Nat.cast_sub hk]
    unfold size
    ring]
  exact Real.cos_pi_sub _

private theorem model_poly (hγ : 0 < γ) (hd : 0 < d) :
    (model n γ d hγ hd).matrix.charpoly =
      (show Nodes (n+1) from ⟨node n γ d, node_strictAnti hγ hd⟩).polynomial := by
  let S : Nodes (n+1) := ⟨node n γ d, node_strictAnti hγ hd⟩
  apply S.eq_polynomial (Matrix.charpoly_monic _)
    (by simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
  intro i
  apply Matrix.mem_spectrum_iff_isRoot_charpoly.mp
  rw [model_spectrum]
  exact ⟨i, rfl⟩

theorem model_reflected (hγ : 0 < γ) (hd : 0 < d) :
    model n d γ hd hγ = reflected (model n γ d hγ hd) := by
  let S : Nodes (n+1) := ⟨node n d γ, node_strictAnti hd hγ⟩
  let J := model n γ d hγ hd
  have hp : (reflected J).matrix.charpoly = S.polynomial := by
    apply S.eq_polynomial (Matrix.charpoly_monic _)
      (by simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
    intro i
    apply Matrix.mem_spectrum_iff_isRoot_charpoly.mp
    rw [reflected_spectrum]
    change -node n d γ i ∈ spectrum ℝ (model n γ d hγ hd).matrix
    rw [model_spectrum, node_swap hγ hd, neg_neg]
    exact ⟨i.rev, rfl⟩
  let K : Fiber (n+1) S.polynomial := ⟨model n d γ hd hγ, model_irreducible hd hγ, model_poly hd hγ⟩
  let L : Fiber (n+1) S.polynomial := ⟨reflected J,
    affine_irreducible (model_irreducible hγ hd) (by norm_num : (-1:ℝ) ≠ 0) 0, hp⟩
  have hK : K.val.matrix.submatrix Fin.rev Fin.rev = K.val.matrix := model_persymmetric hd hγ
  have hL : L.val.matrix.submatrix Fin.rev Fin.rev = L.val.matrix := reflected_symmetric (model_persymmetric hγ hd)
  exact congrArg Subtype.val ((exists_unique_persymmetric S).unique hK hL)

theorem model_reflected_matrix (hγ : 0 < γ) (hd : 0 < d) :
    alternating (n+1) * (model n d γ hd hγ).matrix * alternating (n+1) =
      -(model n γ d hγ hd).matrix := by
  have hS : alternating (n+1) * alternating (n+1) = 1 := by
    rw [alternating, Matrix.diagonal_mul_diagonal]
    ext i j
    rw [← Matrix.diagonal_one]
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← pow_two, alternating_sq]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]
  rw [model_reflected hγ hd, reflected_matrix, Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  calc
    _ = (alternating (n+1) * alternating (n+1)) * (model n γ d hγ hd).matrix *
        (alternating (n+1) * alternating (n+1)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hS, Matrix.one_mul, Matrix.mul_one]

/-- The orthonormal polynomials in the paper's positive first-site measure. -/
def modelPolynomial (n : ℕ) (γ d : ℝ) (hγ : 0 < γ) (hd : 0 < d) (m : Fin (n+1)) : ℝ[X] :=
  (groundStateMeasure (model n γ d hγ hd) (model_irreducible hγ hd)).orthogonalPolynomial m

private theorem normalizedLeading_eq_groundPolynomial (J : Jacobi (n+1)) (hJ : J.Irreducible)
    (i : Fin (n+1)) :
    normalizedLeading J i = (groundStateMeasure J hJ).orthogonalPolynomial i := by
  let S := orderedJacobiNodes J hJ
  let L : Fiber (n+1) S.polynomial := ⟨J, hJ, orderedJacobiNodes_charpoly J hJ⟩
  let M := groundStateMeasure J hJ
  have h : M.reconstructed = J :=
    congrArg Subtype.val (reconstruct_spectralWeights S L)
  have hp := normalizedLeading_eq_orthogonalPolynomial M i
  rw [h] at hp
  exact hp

theorem modelPolynomial_swap (hγ : 0 < γ) (hd : 0 < d) (m : Fin (n+1)) (x : ℝ) :
    (modelPolynomial n d γ hd hγ m).eval x =
      (-1:ℝ)^m.val * (modelPolynomial n γ d hγ hd m).eval (-x) := by
  rw [modelPolynomial, modelPolynomial, ← normalizedLeading_eq_groundPolynomial,
    ← normalizedLeading_eq_groundPolynomial, model_reflected hγ hd]
  have hlink (J : Jacobi (n+1)) : (reflected J).data.linkProduct m = J.data.linkProduct m := by
    simp [reflected, affine, JacobiData.linkProduct]
  simp only [normalizedLeading, Polynomial.eval_mul, Polynomial.eval_C, hlink]
  rw [reflected_leading_eval (model n γ d hγ hd) m.val (by omega) x]
  ring

end
end PersymmetricExtremals.Finite.CosineModel
