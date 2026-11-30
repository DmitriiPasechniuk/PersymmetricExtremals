import PersymmetricExtremals.Finite.CornerResolvent
import PersymmetricExtremals.Finite.GroundState
import PersymmetricExtremals.Finite.Eigenvectors

namespace PersymmetricExtremals.Finite

open Chains Operators Matrix Polynomial Set
open scoped BigOperators
noncomputable section

variable {n : ℕ}

private theorem corner_adjugate_at_eigenvalue (J : Jacobi (n + 1))
    (B : SpectralBasis J.matrix) (k : Fin (n + 1)) :
    (Matrix.scalar (Fin (n + 1)) (B.eigenvalues k) - J.matrix).adjugate 0 (Fin.last n) =
      B.Q 0 k * B.Q (Fin.last n) k * J.matrix.charpoly.derivative.eval (B.eigenvalues k) := by
  rw [B.adjugate_shift, Matrix.mul_apply]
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

theorem jacobi_spectralBasis_injective (J : Jacobi (n + 1)) (hJ : J.Irreducible)
    (B : SpectralBasis J.matrix) : Function.Injective B.eigenvalues := by
  have hprod : 0 < couplingProduct J := by
    unfold couplingProduct
    apply Finset.prod_pos
    intro i _
    have hi : i.castSucc ≠ i.succ := by
      intro h
      have h' := congrArg Fin.val h
      simp at h'
    rw [Jacobi.matrix, JacobiData.matrix_apply, ite_eq_right hi]
    simpa only [Fin.val_castSucc, Fin.val_succ, ite_true, Nat.zero_add] using
      Real.sqrt_pos.mpr (hJ (i.val + 1) (by omega) (by omega))
  intro i j hij
  by_contra hne
  have hd : J.matrix.charpoly.derivative.eval (B.eigenvalues i) = 0 := by
    rw [B.charpoly_derivative]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)
      (by rw [hij, sub_self])
  have h := corner_adjugate_at_eigenvalue J B i
  rw [corner_adjugate, hd, mul_zero] at h
  exact hprod.ne' h

/-- The simple spectrum, in increasing order before applying reversal. -/
def increasingJacobiSpectrum (J : Jacobi (n + 1)) (hJ : J.Irreducible) : Fin (n + 1) ↪o ℝ := by
  classical
  let B := SpectralBasis.ofHermitian J.matrix J.matrix_isHermitian
  let S := Finset.univ.image B.eigenvalues
  have hcard : S.card = n + 1 := by
    rw [Finset.card_image_of_injective _ (jacobi_spectralBasis_injective J hJ B),
      Finset.card_univ, Fintype.card_fin]
  exact S.orderEmbOfFin hcard

theorem increasingJacobiSpectrum_range (J : Jacobi (n + 1)) (hJ : J.Irreducible) :
    Set.range (increasingJacobiSpectrum J hJ) = spectrum ℝ J.matrix := by
  classical
  rw [J.matrix_isHermitian.spectrum_real_eq_range_eigenvalues]
  rw [increasingJacobiSpectrum, Finset.range_orderEmbOfFin]
  ext x
  simp [SpectralBasis.ofHermitian]

def orderedJacobiNodes (J : Jacobi (n + 1)) (hJ : J.Irreducible) : Nodes (n + 1) where
  value i := increasingJacobiSpectrum J hJ i.rev
  strictAnti := fun _ _ h => (increasingJacobiSpectrum J hJ).strictMono (Fin.rev_lt_rev.mpr h)

theorem orderedJacobiNodes_range (J : Jacobi (n + 1)) (hJ : J.Irreducible) :
    Set.range (orderedJacobiNodes J hJ).value = spectrum ℝ J.matrix := by
  change Set.range (increasingJacobiSpectrum J hJ ∘ Fin.revPerm) = _
  rw [Fin.revPerm.surjective.range_comp, increasingJacobiSpectrum_range]

theorem orderedJacobiNodes_charpoly (J : Jacobi (n + 1)) (hJ : J.Irreducible) :
    J.matrix.charpoly = (orderedJacobiNodes J hJ).polynomial := by
  apply (orderedJacobiNodes J hJ).eq_polynomial (Matrix.charpoly_monic _)
    (by simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
  intro i
  apply Matrix.mem_spectrum_iff_isRoot_charpoly.mp
  rw [← orderedJacobiNodes_range J hJ]
  exact ⟨i, rfl⟩

/-- The first-site spectral measure whose orthonormal polynomials give the Perron vector. -/
def groundStateMeasure (J : Jacobi (n + 1)) (hJ : J.Irreducible) : DiscreteMeasure (n + 1) :=
  let S := orderedJacobiNodes J hJ
  S.measure (spectralWeights S ⟨J, hJ, orderedJacobiNodes_charpoly J hJ⟩)

theorem groundStateMeasure_top (J : Jacobi (n + 1)) (hJ : J.Irreducible) :
    (groundStateMeasure J hJ).node 0 = topEigenvalue J := by
  have h : IsGreatest (spectrum ℝ J.matrix) ((groundStateMeasure J hJ).node 0) := by
    rw [← orderedJacobiNodes_range J hJ]
    refine ⟨⟨0, rfl⟩, ?_⟩
    rintro x ⟨k, rfl⟩
    exact (orderedJacobiNodes J hJ).strictAnti.antitone (Fin.zero_le k)
  exact le_antisymm ((topEigenvalue_max J).2 h.1) (h.2 (topEigenvalue_max J).1)

theorem groundState_polynomial_evaluation (J : Jacobi (n + 1)) (hJ : J.Irreducible)
    (i : Fin (n + 1)) :
    groundState J hJ i = ((groundStateMeasure J hJ).orthogonalPolynomial i).eval (topEigenvalue J) := by
  let S := orderedJacobiNodes J hJ
  let K : Fiber (n + 1) S.polynomial := ⟨J, hJ, orderedJacobiNodes_charpoly J hJ⟩
  let M := groundStateMeasure J hJ
  have hrec : M.reconstructed.matrix = J.matrix :=
    congrArg (fun L : Fiber (n + 1) S.polynomial => L.val.matrix) (reconstruct_spectralWeights S K)
  have htop : M.node 0 = topEigenvalue J := groundStateMeasure_top J hJ
  let B := M.reconstructedBasis
  let v : Fin (n + 1) → ℝ := fun j => B.Q j 0
  let w := Real.sqrt (M.weight 0)
  have hv0 : v 0 = w := M.eigenvectors_first (Nat.succ_pos n) 0
  have hw : 0 < w := Real.sqrt_pos.mpr (M.positive 0)
  have hMA : J.matrix * B.Q = B.Q * Matrix.diagonal B.eigenvalues := by
    calc
      J.matrix * B.Q = M.reconstructed.matrix * B.Q :=
        congrArg (· * B.Q) hrec.symm
      _ = (B.Q * Matrix.diagonal B.eigenvalues * B.Qᵀ) * B.Q :=
        congrArg (· * B.Q) B.reconstruct.symm
      _ = B.Q * Matrix.diagonal B.eigenvalues := by
        rw [Matrix.mul_assoc, B.transpose_mul, Matrix.mul_one]
  have hv : J.matrix *ᵥ v = topEigenvalue J • v := by
    funext j
    have hj := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => A j 0) hMA
    rw [Matrix.mul_diagonal] at hj
    change (J.matrix * B.Q) j 0 = _
    rw [hj]
    change B.Q j 0 * M.node 0 = topEigenvalue J * B.Q j 0
    rw [htop, mul_comm]
  have hu : w⁻¹ • v = groundState J hJ := by
    apply groundState_unique J hJ
    · rw [Matrix.mulVec_smul, hv, smul_comm]
    · change w⁻¹ * v 0 = 1
      rw [hv0, inv_mul_cancel₀ hw.ne']
  rw [← hu]
  change w⁻¹ * B.Q i 0 = _
  rw [M.eigenvectors_polynomial, htop]
  change w⁻¹ * (w * _) = _
  rw [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]

theorem groundState_polynomial_root_lt (J : Jacobi (n + 1)) (hJ : J.Irreducible)
    (i : Fin (n + 1)) {z : ℝ} (hz : ((groundStateMeasure J hJ).orthogonalPolynomial i).IsRoot z) :
    z < topEigenvalue J := by
  let M := groundStateMeasure J hJ
  let p := M.orthogonalPolynomial i
  have htop : M.node 0 = topEigenvalue J := groundStateMeasure_top J hJ
  have hP : 0 < p.eval (M.node 0) := by
    rw [htop, ← groundState_polynomial_evaluation J hJ i]
    exact groundState_pos J hJ i
  by_contra! h
  have hlt : M.node 0 < z := by
    rw [htop]
    refine lt_of_le_of_ne h fun he => ?_
    exact hP.ne' (by rw [htop, he]; exact hz)
  obtain ⟨q, hq⟩ := (dvd_iff_isRoot).mpr hz
  change p = (X - C z) * q at hq
  have hq0 : q.eval (M.node 0) ≠ 0 := by
    intro he
    apply hP.ne'
    rw [hq, eval_mul, he, mul_zero]
  have hqdeg : q.natDegree < i.val := by
    have hp := (M.orthogonalPolynomial_degree i).1
    change p.natDegree = i.val at hp
    rw [hq, natDegree_mul (X_sub_C_ne_zero z) (by
      intro he; exact hq0 (by simp [he])), natDegree_X_sub_C] at hp
    omega
  have horth := M.polynomialBasis_orthogonal_lower hqdeg
  rw [← M.evaluate_orthogonalPolynomial, M.inner_evaluate] at horth
  have hterm (k : Fin (n + 1)) :
      M.weight k * p.eval (M.node k) * q.eval (M.node k) =
      M.weight k * (M.node k - z) * (q.eval (M.node k))^2 := by
    nth_rw 1 [hq]
    simp [eval_mul]
    ring
  change ∑ k, M.weight k * p.eval (M.node k) * q.eval (M.node k) = 0 at horth
  simp_rw [hterm] at horth
  have hnode (k : Fin (n + 1)) : M.node k ≤ M.node 0 :=
    (orderedJacobiNodes J hJ).strictAnti.antitone (Fin.zero_le k)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (s := {0}) (t := Finset.univ)
    (f := fun k : Fin (n + 1) => -(M.weight k * (M.node k - z) * (q.eval (M.node k))^2))
    (Finset.subset_univ _) (fun k _ _ =>
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (M.positive k).le
          (sub_nonpos.mpr ((hnode k).trans hlt.le))) (sq_nonneg _)))
  rw [Finset.sum_singleton, Finset.sum_neg_distrib, horth, neg_zero] at hsum
  exact (not_lt_of_ge hsum) (neg_pos.mpr (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (M.positive 0) (sub_neg.mpr hlt)) (sq_pos_of_ne_zero hq0)))

end
end PersymmetricExtremals.Finite
