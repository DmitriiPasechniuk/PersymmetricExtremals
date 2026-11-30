import PersymmetricExtremals.Finite.CosineAffine
import PersymmetricExtremals.Finite.NodeWeightRatios

namespace PersymmetricExtremals.Finite.CosineModel

open Chains
noncomputable section

variable {β : ℝ} {n : ℕ}

/-- The descending unshifted cosine nodes used in Appendix A.4. -/
def betaModelNodes (hβ : -1 < β) (n : ℕ) : Nodes (n+1) where
  value := node n (1/2) (betaRight β)
  strictAnti := node_strictAnti (by norm_num) (betaRight_pos hβ)

/-- The comparison chain occupying its unshifted polynomial fibre. -/
def betaModelFiber (hβ : -1 < β) (n : ℕ) : Fiber (n+1) (betaModelNodes hβ n).polynomial :=
  ⟨betaModel hβ n,model_irreducible (by norm_num) (betaRight_pos hβ),by
    apply (betaModelNodes hβ n).eq_polynomial (Matrix.charpoly_monic _)
      (by simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin])
    intro i
    apply Matrix.mem_spectrum_iff_isRoot_charpoly.mp
    rw [model_spectrum]
    exact ⟨i,rfl⟩⟩

/-- The same chain after the article's affine normalization. -/
def shiftedModelFiber (hβ : -1 < β) (n : ℕ) : Fiber (n+1) (shiftedNodes hβ n).polynomial :=
  ⟨shiftedModel hβ n,
    affine_irreducible (model_irreducible (by norm_num) (betaRight_pos hβ))
      (sub_pos.mpr (epsilon_lt_one hβ)).ne' (epsilon β n),
    shiftedModel_charpoly hβ⟩

private theorem shiftedModel_gapProduct (hβ : -1 < β) (i : Fin (n+1)) :
    (shiftedNodes hβ n).gapProduct i =
      (1-epsilon β n)^n*(betaModelNodes hβ n).gapProduct i := by
  let c := 1-epsilon β n
  let S := betaModelNodes hβ n
  have hc : 0<c := sub_pos.mpr (epsilon_lt_one hβ)
  have h (j : Fin (n+1)) :
      |(shiftedNodes hβ n).value i-(shiftedNodes hβ n).value j| = c*|S.value i-S.value j| := by
    have he : (shiftedNodes hβ n).value i-(shiftedNodes hβ n).value j =
        c*(S.value i-S.value j) := by
      unfold shiftedNodes S betaModelNodes c
      dsimp only
      ring
    rw [he,abs_mul,abs_of_pos hc]
  unfold Nodes.gapProduct
  simp_rw [h]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp only [Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel]
  rfl

private theorem shiftedModel_persymmetricWeights (hβ : -1 < β) (i : Fin (n+1)) :
    (shiftedNodes hβ n).persymmetricWeights.val i =
      (betaModelNodes hβ n).persymmetricWeights.val i := by
  let c := (1-epsilon β n)^n
  let S := betaModelNodes hβ n
  let S₀ := shiftedNodes hβ n
  have hc : 0<c := pow_pos (sub_pos.mpr (epsilon_lt_one hβ)) _
  have hGap (k : Fin (n+1)) : S₀.gapProduct k=c*S.gapProduct k :=
    shiftedModel_gapProduct hβ k
  have hD : S₀.derivativeNormalizer=S.derivativeNormalizer/c := by
    unfold Nodes.derivativeNormalizer
    simp_rw [← Nodes.gapProduct_eq_derivative,hGap]
    change (∑ k, (c*S.gapProduct k)⁻¹) = (∑ k, (S.gapProduct k)⁻¹)/c
    simp only [mul_inv_rev, div_eq_mul_inv, Finset.sum_mul]
  change |S₀.polynomial.derivative.eval (S₀.value i)|⁻¹/S₀.derivativeNormalizer =
    |S.polynomial.derivative.eval (S.value i)|⁻¹/S.derivativeNormalizer
  rw [← Nodes.gapProduct_eq_derivative,← Nodes.gapProduct_eq_derivative,
    hD,hGap]
  field_simp [hc.ne', S.derivativeNormalizer_pos.ne', (S.gapProduct_pos i).ne']

theorem cosine_spectral_weights_shifted (hβ : -1 < β) (i : Fin (n+1)) :
    (spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).val i =
      (spectralWeights (shiftedNodes hβ n) (shiftedModelFiber hβ n)).val i := by
  rw [symmetric_weights (betaModelNodes hβ n) (betaModelFiber hβ n)
      (model_persymmetric (by norm_num) (betaRight_pos hβ)),
    symmetric_weights (shiftedNodes hβ n) (shiftedModelFiber hβ n)
      (shiftedModel_persymmetric hβ)]
  exact (shiftedModel_persymmetricWeights hβ i).symm

theorem cosine_spectral_weights_reweighted (hβ : -1 < β) (i : Fin (n+1)) :
    let S := articleNodes β hβ (n+1)
    let S₀ := shiftedNodes hβ n
    let w₀ := (spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).val
    let W (k : Fin (n+1)) := w₀ k*S₀.gapRatio S k
    (spectralWeights S (persymmetricJacobi β hβ n)).val i =
      (∑ k, W k)⁻¹*W i := by
  dsimp only
  let S := articleNodes β hβ (n+1)
  let S₀ := shiftedNodes hβ n
  let w₀ := (spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).val
  have hw (k : Fin (n+1)) : w₀ k=S₀.persymmetricWeights.val k := by
    change (spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).val k =
      (shiftedNodes hβ n).persymmetricWeights.val k
    rw [cosine_spectral_weights_shifted hβ k,
      symmetric_weights _ _ (shiftedModel_persymmetric hβ)]
  change (spectralWeights S (reconstructFiber S S.persymmetricWeights)).val i =
    (∑ k, w₀ k*S₀.gapRatio S k)⁻¹*(w₀ i*S₀.gapRatio S i)
  rw [spectralWeights_reconstruct]
  simp_rw [hw]
  exact S₀.persymmetricWeights_gapRatio S i

end
end PersymmetricExtremals.Finite.CosineModel
