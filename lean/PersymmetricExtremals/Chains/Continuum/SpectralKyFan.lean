import PersymmetricExtremals.Chains.Continuum.SpectralQuadratic

namespace PersymmetricExtremals.Chains.Continuum.PositiveSpectralData

open scoped InnerProductSpace BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T : E →L[ℝ] E}

/-- Ky Fan's upper bound for a finite orthonormal family, including the zero
padding of the ordered positive spectrum. -/
theorem orthonormal_sum_quadratic_le (D : PositiveSpectralData T) {n : ℕ}
    (u : Fin n → E) (hu : Orthonormal ℝ u) :
    (∑ i, inner ℝ (u i) (T (u i))) ≤ ∑ j ∈ Finset.range n, D.eigenvalue j := by
  classical
  let S := spectralSelected D.summable n
  let level := D.eigenvalue n
  let w (k : D.Index) := ∑ i, inner ℝ (D.basis k) (u i)^2
  have hw₀ (k : D.Index) : 0≤w k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw₁ (k : D.Index) : w k≤1 := by
    have h := hu.sum_inner_products_le (s := Finset.univ) (D.basis k)
    rw [D.basis.orthonormal.norm_eq_one, one_pow] at h
    refine le_trans ?_ h
    apply le_of_eq
    unfold w
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm (D.basis k) (u i)]
  have hw : HasSum w (n:ℝ) := by
    have h := hasSum_sum (s := Finset.univ) (fun i : Fin n => fun _ => basis_hasSum_sq D.basis (u i))
    simpa only [w, hu.norm_eq_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using h
  have hE : HasSum (fun k => D.eig k*w k) (∑ i, inner ℝ (u i) (T (u i))) := by
    have h := hasSum_sum (s := Finset.univ)
      (fun i : Fin n => fun _ => eigenbasis_quadratic_hasSum D.basis T D.equation (u i))
    simpa only [w, Finset.mul_sum] using h
  have hL : HasSum (fun k => (D.eig k-level)*w k)
      ((∑ i, inner ℝ (u i) (T (u i)))-level*(n:ℝ)) := by
    convert hE.sub (hw.mul_left level) using 1
    funext k
    exact sub_mul _ _ _
  let g (k : D.Index) := if k ∈ S then D.eig k-level else 0
  have hR : HasSum g (∑ k ∈ S, (D.eig k-level)) := by
    have h : HasSum g (∑ k ∈ S, g k) := hasSum_sum_of_ne_finset_zero (s := S) (by
      intro k hk
      simp only [g,ite_eq_right hk])
    convert h using 1
    apply Finset.sum_congr rfl
    intro k hk
    exact (ite_eq_left hk).symm
  have hcmp (k : D.Index) : (D.eig k-level)*w k≤g k := by
    by_cases hk : k ∈ S
    · have hbase : level≤D.eig k := spectralSelected_ge_last D.summable D.nonneg n
        (spectralSelected_mono D.summable (Nat.le_succ n) hk)
      calc
        _ ≤ (D.eig k-level)*1 := mul_le_mul_of_nonneg_left (hw₁ k) (sub_nonneg.mpr hbase)
        _ = _ := by simp only [g,hk,ite_true,mul_one]
    · simp only [g,ite_eq_right hk]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (spectralSorted_max D.summable n hk)) (hw₀ k)
  have hcard : level*(S.card:ℝ)=level*(n:ℝ) := by
    by_cases hzero : level=0
    · simp only [hzero,zero_mul]
    · change (spectralNext D.summable S).elim 0 D.eig ≠ 0 at hzero
      cases hk : spectralNext D.summable S with
      | none => exact (hzero (by simp only [hk,Option.elim_none])).elim
      | some k =>
        have hh := spectralNext_some D.summable hk
        have hcard' : S.card=n := spectralSelected_card_of_missing D.summable n hh.1 hh.2.1
        rw [hcard']
  have hsum : (∑ k ∈ S, (D.eig k-level)) = (∑ j ∈ Finset.range n, D.eigenvalue j)-level*(n:ℝ) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm (S.card:ℝ) level,hcard]
    exact congrArg (fun r : ℝ => r-level*(n:ℝ)) (spectralSelected_sum D.summable n)
  exact (sub_le_sub_iff_right (level*(n:ℝ))).1 ((hasSum_le hcmp hL hR).trans_eq hsum)

end
end PersymmetricExtremals.Chains.Continuum.PositiveSpectralData
