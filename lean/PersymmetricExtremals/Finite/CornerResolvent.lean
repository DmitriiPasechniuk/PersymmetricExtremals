import PersymmetricExtremals.Finite.Article

namespace PersymmetricExtremals.Finite

open Chains Operators Matrix Polynomial
open scoped BigOperators Topology

noncomputable section

variable {n : ℕ}

/-- The product of the couplings of the path. -/
def couplingProduct (J : Jacobi (n + 1)) : ℝ :=
  ∏ k : Fin n, J.matrix k.castSucc k.succ

theorem corner_adjugate (J : Jacobi (n + 1)) (x : ℝ) :
    (Matrix.scalar (Fin (n + 1)) x - J.matrix).adjugate 0 (Fin.last n) =
      couplingProduct J := by
  let M := Matrix.scalar (Fin (n + 1)) x - J.matrix
  change M.adjugate 0 (Fin.last n) = _
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.val_zero, add_zero, Fin.val_last,
    Fin.succAbove_last, Fin.succAbove_zero]
  have hzero (i j : Fin n) (hij : i < j) : M i.castSucc j.succ = 0 := by
    have h' : i.val < j.val := hij
    have hn : i.castSucc ≠ j.succ := by
      intro h
      have he := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at he
      omega
    have h₁ : i.val ≠ j.val := ne_of_lt h'
    have h₂ : j.val + 1 + 1 ≠ i.val := by omega
    simp [M, Matrix.scalar_apply, Chains.Jacobi.matrix, JacobiData.matrix_apply, hn, h₁, h₂]
  have ht : (M.submatrix Fin.castSucc Fin.succ).IsLowerTriangular := by
    intro i j hij
    exact hzero i j hij
  rw [Matrix.det_of_isLowerTriangular _ ht]
  have he (i : Fin n) : M i.castSucc i.succ = -J.matrix i.castSucc i.succ := by
    have h : i.castSucc ≠ i.succ := by
      intro he
      have h' := congrArg Fin.val he
      simp at h'
    simp [M, Matrix.scalar_apply, h]
  have hh (i : Fin n) : -J.matrix i.castSucc i.succ = (-1) * J.matrix i.castSucc i.succ := by simp
  simp only [Matrix.submatrix_apply, he, hh, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, couplingProduct]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

theorem corner_resolvent (S : Nodes (n + 1)) (J : Fiber (n + 1) S.polynomial) (x : ℝ) :
    (Matrix.scalar (Fin (n + 1)) x - J.val.matrix)⁻¹ 0 (Fin.last n) =
      couplingProduct J.val / S.polynomial.eval x := by
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, corner_adjugate,
    ← eval_charpoly, J.property.2, div_eq_mul_inv, mul_comm]

theorem corner_residue (S : Nodes (n + 1)) (J : Fiber (n + 1) S.polynomial) (k : Fin (n + 1)) :
    Filter.Tendsto (fun x =>
      (x - S.value k) * (Matrix.scalar (Fin (n + 1)) x - J.val.matrix)⁻¹ 0 (Fin.last n))
      (𝓝[≠] (S.value k)) (𝓝 (couplingProduct J.val / S.polynomial.derivative.eval (S.value k))) := by
  have hroot : S.polynomial.IsRoot (S.value k) := by
    unfold Polynomial.IsRoot Nodes.polynomial
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  have hq' : S.polynomial.derivative.eval (S.value k) = q.eval (S.value k) := by
    rw [hq, derivative_mul, derivative_X_sub_C, one_mul]
    simp
  have hqne : q.eval (S.value k) ≠ 0 := hq' ▸ S.derivative_ne_zero k
  rw [hq']
  have hlim : Filter.Tendsto (fun x => couplingProduct J.val / q.eval x) (𝓝[≠] S.value k)
      (𝓝 (couplingProduct J.val / q.eval (S.value k))) :=
    ((continuousAt_const.div q.continuous.continuousAt hqne).tendsto).mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  have he := congrArg (Polynomial.eval x) hq
  rw [corner_resolvent, he, eval_mul, eval_sub, eval_X, eval_C, ← mul_div_assoc,
    mul_div_mul_left _ _ (sub_ne_zero.mpr hx)]

theorem corner_residue_eigenvector (S : Nodes (n + 1)) (J : Fiber (n + 1) S.polynomial)
    (k : Fin (n + 1)) :
    let B := orderedBasis S J.val J.property
    couplingProduct J.val / S.polynomial.derivative.eval (S.value k) =
      B.Q 0 k * B.Q (Fin.last n) k := by
  let B := orderedBasis S J.val J.property
  have hk : B.eigenvalues k = S.value k := congrFun (orderedBasis_values S J.val J.property) k
  have hp : J.val.matrix.charpoly.derivative.eval (B.eigenvalues k) =
      S.polynomial.derivative.eval (B.eigenvalues k) :=
    congrArg (fun P : ℝ[X] => P.derivative.eval (B.eigenvalues k)) J.property.2
  apply (div_eq_iff (S.derivative_ne_zero k)).mpr
  rw [← corner_adjugate J.val (S.value k), ← hk, ← hp, B.adjugate_shift, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [Finset.sum_eq_single k]
  · rw [B.charpoly_derivative]
    ring
  · intro j _ hj
    have hz : (∏ t ∈ Finset.univ.erase j, (B.eigenvalues k - B.eigenvalues t)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ k⟩)
      simp
    rw [hz]
    ring
  · simp

end
end PersymmetricExtremals.Finite
