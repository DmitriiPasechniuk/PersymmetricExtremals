import PersymmetricExtremals.Chains.Green.Positivity

namespace PersymmetricExtremals.Finite

open Chains Operators Matrix Polynomial Unitary
open scoped BigOperators ComplexOrder
noncomputable section

/-- The top eigenvalue of the Jacobi matrix, as the maximum of the eigenvalue list. -/
def topEigenvalue {n : ℕ} (J : Jacobi (n + 1)) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ J.matrix_isHermitian.eigenvalues

theorem topEigenvalue_max {n : ℕ} (J : Jacobi (n + 1)) :
    IsGreatest (spectrum ℝ J.matrix) (topEigenvalue J) := by
  let h := J.matrix_isHermitian
  rw [h.spectrum_real_eq_range_eigenvalues]
  obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup' (f := h.eigenvalues)
    (⟨0, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (n + 1))).Nonempty)
  refine ⟨⟨i, hsup.symm⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact Finset.le_sup' _ (Finset.mem_univ j)

private theorem pencil_semidefinite {n : ℕ} (J : Jacobi (n + 1)) :
    (Matrix.scalar (Fin (n + 1)) (topEigenvalue J) - J.matrix).PosSemidef := by
  let hM := J.matrix_isHermitian
  have hp : (aeval J.matrix (C (topEigenvalue J) - X)).PosSemidef := by
    rw [hM.spectral_theorem, Polynomial.aeval_algHom_apply]
    simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, aeval_diagonal,
      RCLike.ofReal_real_eq_id, id_eq, eval_sub, eval_C, eval_X]
    apply isUnit_coe.posSemidef_star_right_conjugate_iff.mpr
    apply posSemidef_diagonal_iff.mpr
    intro i
    simpa only [Pi.zero_apply] using sub_nonneg.mpr
      ((topEigenvalue_max J).2 (hM.eigenvalues_mem_spectrum_real i))
  simpa [map_sub, Polynomial.aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    Matrix.scalar] using hp

/-- Normalized positive Perron vector for the irreducible path. -/
theorem positive_top_eigenvector {n : ℕ} (J : Jacobi (n + 1)) (hJ : J.Irreducible) :
    ∃ u : Fin (n + 1) → ℝ, u 0 = 1 ∧ (∀ i, 0 < u i) ∧
      J.matrix *ᵥ u = topEigenvalue J • u := by
  classical
  let zeta := topEigenvalue J
  let hM := J.matrix_isHermitian
  obtain ⟨k, hk⟩ := hM.spectrum_real_eq_range_eigenvalues ▸ (topEigenvalue_max J).1
  let x : Fin (n + 1) → ℝ := hM.eigenvectorBasis k
  have hx : J.matrix *ᵥ x = zeta • x := by
    change J.matrix *ᵥ x = topEigenvalue J • x
    rw [← hk]
    exact hM.mulVec_eigenvectorBasis k
  have hxne : x ≠ 0 := by
    intro hz
    have hz' : hM.eigenvectorBasis k = 0 := by apply PiLp.ext; intro i; exact congrFun hz i
    exact hM.eigenvectorBasis.toBasis.ne_zero k hz'
  let A := Matrix.scalar (Fin (n + 1)) zeta - J.matrix
  have hA : A.PosSemidef := pencil_semidefinite J
  have hAx : A *ᵥ x = 0 := by simp [A, sub_mulVec, hx]
  let z : Fin (n + 1) → ℝ := fun i => |x i|
  have hz0 (i : Fin (n + 1)) : 0 ≤ z i := abs_nonneg _
  have hle : z ⬝ᵥ (A *ᵥ z) ≤ x ⬝ᵥ (A *ᵥ x) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : i = j
    · subst j
      simp only [z]
      calc
        |x i| * (A i i * |x i|) = A i i * |x i|^2 := by ring
        _ ≤ x i * (A i i * x i) := by rw [sq_abs]; apply le_of_eq; ring
    · have hJij : 0 ≤ J.matrix i j := by
        rw [Jacobi.matrix, JacobiData.matrix_apply, ite_eq_right h]
        split_ifs <;> positivity
      have hAij : A i j ≤ 0 := by
        simpa [A, Matrix.scalar_apply, h] using hJij
      calc
        _ = A i j * |x i * x j| := by rw [abs_mul]; change |x i| * (A i j * |x j|) = _; ring
        _ ≤ A i j * (x i * x j) :=
          mul_le_mul_of_nonpos_left (le_abs_self _) hAij
        _ = _ := by ring
  have hAz : A *ᵥ z = 0 := by
    rw [hAx, dotProduct_zero] at hle
    apply (hA.dotProduct_mulVec_zero_iff).mp
    exact le_antisymm (by simpa using hle) (by simpa using hA.dotProduct_mulVec_nonneg z)
  have hz : J.matrix *ᵥ z = zeta • z := by
    simpa [A, sub_mulVec, sub_eq_zero, eq_comm] using hAz
  have neighbor_zero {i j : Fin (n + 1)} (hi : z i = 0) (hij : 0 < J.matrix i j) : z j = 0 := by
    have hrow : ∑ m, J.matrix i m * z m = 0 := by
      have h := congrFun hz i
      simpa [mulVec, dotProduct, hi] using h
    have hn (m : Fin (n + 1)) : 0 ≤ J.matrix i m * z m := by
      by_cases him : i = m
      · subst m
        simp [hi]
      · have hJm : 0 ≤ J.matrix i m := by
          rw [Jacobi.matrix, JacobiData.matrix_apply, ite_eq_right him]
          split_ifs <;> positivity
        exact mul_nonneg hJm (hz0 m)
    have h := Finset.single_le_sum (fun m (_ : m ∈ Finset.univ) => hn m) (Finset.mem_univ j)
    rw [hrow] at h
    exact le_antisymm (nonpos_of_mul_nonpos_right h hij) (hz0 j)
  have link (i : Fin n) : 0 < J.matrix i.castSucc i.succ := by
    rw [Jacobi.matrix, JacobiData.matrix_apply, ite_eq_right (by intro h; have h' := congrArg Fin.val h; simp at h')]
    simpa only [Fin.val_castSucc, Fin.val_succ, ite_true, Nat.zero_add] using
      Real.sqrt_pos.mpr (hJ (i.val + 1) (by omega) (by omega))
  have link' (i : Fin n) : 0 < J.matrix i.succ i.castSucc := by
    have he := congr_fun (congr_fun hM.eq i.castSucc) i.succ
    have he' : J.matrix i.succ i.castSucc = J.matrix i.castSucc i.succ := by simpa using he
    exact he' ▸ link i
  have hprev : ∀ k (hk : k < n + 1), z ⟨k, hk⟩ = 0 → z 0 = 0 := by
    intro k
    induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro hk h
      exact ih (by omega) (neighbor_zero (i := (⟨k, by omega⟩ : Fin n).succ) h
        (link' ⟨k, by omega⟩))
  have hnext : ∀ k (hk : k < n + 1), z 0 = 0 → z ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro hk h
      exact neighbor_zero (i := (⟨k, by omega⟩ : Fin n).castSucc) (ih (by omega) h)
        (link ⟨k, by omega⟩)
  have hzpos (i : Fin (n + 1)) : 0 < z i := by
    refine lt_of_le_of_ne (hz0 i) fun h => ?_
    have hzbase := hprev i.val i.isLt h.symm
    apply hxne
    funext j
    exact abs_eq_zero.mp (hnext j.val j.isLt hzbase)
  refine ⟨(z 0)⁻¹ • z, ?_, fun i => mul_pos (inv_pos.mpr (hzpos 0)) (hzpos i), ?_⟩
  · exact inv_mul_cancel₀ (hzpos 0).ne'
  · rw [Matrix.mulVec_smul, hz, smul_comm]

end
end PersymmetricExtremals.Finite
