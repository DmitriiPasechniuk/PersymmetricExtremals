import PersymmetricExtremals.Chains.Finite.PositivePerturbation
import PersymmetricExtremals.Chains.Continuum.FiniteAntitoneSorting
import PersymmetricExtremals.Chains.Continuum.OrderedSpectrumStability
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

namespace PersymmetricExtremals.Chains.Jacobi

open Continuum Operators Matrix Polynomial Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ} (J : Jacobi N)

private def indexEquiv : Fin N ≃ Fin (Fintype.card (Fin N)) := (finCongr (Fintype.card_fin N)).symm

/-- Eigenvalues of the chain in descending order, with multiplicity. -/
def orderedRealEigenvalues (i : Fin N) : ℝ := J.matrix_isHermitian.eigenvalues₀ (indexEquiv i)

theorem orderedRealEigenvalues_antitone : Antitone J.orderedRealEigenvalues := by
  intro i j hij
  exact J.matrix_isHermitian.eigenvalues₀_antitone (show (indexEquiv i) ≤ indexEquiv j from hij)

theorem orderedRealEigenvalues_charpoly :
    J.matrix.charpoly=∏ i : Fin N, (X-Polynomial.C (J.orderedRealEigenvalues i)) := by
  rw [J.matrix_isHermitian.charpoly_eq]
  let e₀ : Fin N ≃ Fin (Fintype.card (Fin N)) := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm
  apply Fintype.prod_equiv (e₀.trans indexEquiv.symm)
  intro i
  change X-Polynomial.C (J.matrix_isHermitian.eigenvalues₀ (e₀ i)) =
    X-Polynomial.C (J.matrix_isHermitian.eigenvalues₀ (indexEquiv (indexEquiv.symm (e₀ i))))
  rw [Equiv.apply_symm_apply]

/-- A descending enumeration with the same characteristic polynomial is
  the chosen one, even at repeated eigenvalues. -/
theorem eq_orderedRealEigenvalues (ζ : Fin N → ℝ) (hζ : Antitone ζ)
    (h : J.matrix.charpoly=∏ i, (X-Polynomial.C (ζ i))) : ζ=J.orderedRealEigenvalues := by
  classical
  let fm (u : Fin N → ℝ) := (Finset.univ : Finset (Fin N)).val.map u
  have hr (u : Fin N → ℝ) : (∏ i, (X-Polynomial.C (u i))).roots=fm u := by
    have hMap : (∏ i, (X-Polynomial.C (u i)))=((fm u).map (fun x => X-Polynomial.C x)).prod := by
      unfold fm
      rw [Multiset.map_map]
      rfl
    rw [hMap, roots_multiset_prod_X_sub_C]
  have he : fm ζ=fm J.orderedRealEigenvalues := by
    rw [← hr ζ,← hr J.orderedRealEigenvalues,← h,← J.orderedRealEigenvalues_charpoly]
  have hSorted (u : Fin N → ℝ) (hu : Antitone u) : (fm u).sort (· ≥ ·) = List.ofFn u := by
    simp only [fm,Fin.univ_val_map,Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq,← List.sortedGE_iff_pairwise]
    exact hu.sortedGE_ofFn
  apply List.ofFn_inj.mp
  rw [← hSorted ζ hζ,← hSorted _ J.orderedRealEigenvalues_antitone,he]

private def orderedBasis : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr J.matrix_isHermitian).eigenvectorBasis
    finrank_euclideanSpace).reindex indexEquiv.symm

private theorem toEuclideanCLM_orderedBasis (i : Fin N) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) J.matrix (J.orderedBasis i)=
      J.orderedRealEigenvalues i • J.orderedBasis i := by
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) J.matrix).toLinearMap _ = _
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  simpa only [orderedBasis,OrthonormalBasis.reindex_apply,Equiv.symm_symm,
    orderedRealEigenvalues,Matrix.IsHermitian.eigenvalues₀,RCLike.ofReal_real_eq_id,id_eq] using
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr J.matrix_isHermitian).apply_eigenvectorBasis
      finrank_euclideanSpace (indexEquiv i)

theorem orderedRealEigenvalues_abs_le (i : Fin N) : |J.orderedRealEigenvalues i|≤opNorm J.matrix := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) J.matrix).le_opNorm (J.orderedBasis i)
  rw [J.toEuclideanCLM_orderedBasis,norm_smul,J.orderedBasis.orthonormal.norm_eq_one,
    mul_one,Real.norm_eq_abs,Matrix.l2_opNorm_toEuclideanCLM] at h
  simpa only [mul_one,opNorm] using h

/-- Shifting a contractive matrix by the identity relates these signed levels
  to the positive ordered spectrum used by min–max. -/
theorem orderedSpectrum_matrix_add_one (hc : opNorm J.matrix < 1) (i : Fin N) :
    orderedSpectrum (Matrix.toEuclideanCLM (𝕜 := ℝ) (1+J.matrix)) i.val = 1+J.orderedRealEigenvalues i := by
  let a (k : Fin N) := 1+J.orderedRealEigenvalues k
  have hp (k : Fin N) : 0<a k := by
    have h := (J.orderedRealEigenvalues_abs_le k).trans_lt hc
    change 0<1+J.orderedRealEigenvalues k
    linarith only [(abs_lt.mp h).1]
  let D : PositiveSpectralData (Matrix.toEuclideanCLM (𝕜 := ℝ) (1+J.matrix)) := {
    Index := Fin N
    basis := J.orderedBasis.toHilbertBasis
    eig := a
    equation k := by
      rw [map_add,map_one]
      simp only [OrthonormalBasis.coe_toHilbertBasis,_root_.add_apply,
        one_apply_eq_self,J.toEuclideanCLM_orderedBasis,a,add_smul,one_smul]
    nonneg k := (hp k).le
    summable := Summable.of_finite }
  rw [orderedSpectrum_eq_of_data D]
  change spectralSorted D.summable i.val = a i
  rw [spectralSorted_fin_antitone (fun _ _ hk => add_le_add le_rfl (J.orderedRealEigenvalues_antitone hk))
    hp D.summable, dite_eq_left i.isLt]

/-- A spectral gap at one makes contractivity an open condition along the
  perturbation. -/
theorem positivePerturbation_eventually_contractive (hc : opNorm J.matrix < 1) :
    ∀ᶠ t in 𝓝 (0:ℝ), opNorm (J.positivePerturbation t).matrix < 1 := by
  have h : Tendsto (fun t => opNorm (J.positivePerturbation t).matrix) (𝓝 (0:ℝ))
      (𝓝 (opNorm J.matrix)) := by
    simpa only [J.positivePerturbation_zero] using
      (J.positivePerturbation_opNorm_continuous.continuousAt (x := (0:ℝ))).tendsto
  exact h.eventually_lt tendsto_const_nhds hc

/-- The ordered levels of the perturbation converge entry by entry even
  when some of the eigenvalues coincide. -/
theorem positivePerturbation_levels_continuousAt (hc : opNorm J.matrix < 1) (i : Fin N) :
    ContinuousAt (fun t => (J.positivePerturbation t).orderedRealEigenvalues i) 0 := by
  let A (t : ℝ) := Matrix.toEuclideanCLM (𝕜 := ℝ) (1+(J.positivePerturbation t).matrix)
  have hCLM : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ => Matrix.toEuclideanCLM (𝕜 := ℝ) M) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin N)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hA : Continuous A := hCLM.comp (continuous_const.add J.positivePerturbation_matrix_continuous)
  have hp (t : ℝ) : IsCompactOperator (A t) := isCompactOperator_of_locallyCompactSpace_dom (A t)
  have hsym (t : ℝ) : (A t).IsSymmetric := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (1+(J.positivePerturbation t).matrix)).toLinearMap.IsSymmetric
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_one.add (J.positivePerturbation t).matrix_isHermitian)
  have hζ := tendsto_orderedSpectrum (hA.continuousAt (x := (0:ℝ))).tendsto
    (Eventually.of_forall hp) (Eventually.of_forall hsym) (hp 0) (hsym 0) i.val
  have hval : orderedSpectrum (A 0) i.val=1+J.orderedRealEigenvalues i := by
    unfold A
    rw [J.positivePerturbation_zero]
    exact J.orderedSpectrum_matrix_add_one hc i
  rw [hval] at hζ
  have hsub := hζ.sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [add_sub_cancel_left] at hsub
  change Tendsto (fun t => (J.positivePerturbation t).orderedRealEigenvalues i) (𝓝 (0:ℝ))
    (𝓝 ((J.positivePerturbation 0).orderedRealEigenvalues i))
  rw [J.positivePerturbation_zero]
  refine hsub.congr' ((J.positivePerturbation_eventually_contractive hc).mono ?_)
  intro t ht
  change orderedSpectrum (A t) i.val-1=(J.positivePerturbation t).orderedRealEigenvalues i
  rw [(J.positivePerturbation t).orderedSpectrum_matrix_add_one ht i,add_sub_cancel_left]

end
end PersymmetricExtremals.Chains.Jacobi
