import PersymmetricExtremals.Jacobi.AppendixOrthogonalizationData

namespace PersymmetricExtremals

open Polynomial Matrix Real InnerProductSpace PersymmetricExtremals.Finite.CosineModel
open scoped InnerProductSpace
noncomputable section

variable {β : ℝ} (hβ : -1<β) {n : ℕ}

private theorem appendix_model_norm_square (p : ℝ[X]) :
    ‖(shiftedModelMeasure hβ n).evaluate p‖^2=
      ∑ k : Fin (n+1), appendixPolynomialWeight hβ k*|p.eval ((shiftedNodes hβ n).value k)|^2 := by
  let M := shiftedModelMeasure hβ n
  change ‖M.evaluate p‖^2=_
  rw [←real_inner_self_eq_norm_sq,M.inner_evaluate]
  simp_rw [sq_abs,sq]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ((Finite.spectralWeights (shiftedNodes hβ n) (shiftedModelFiber hβ n)).val k)*
    p.eval ((shiftedNodes hβ n).value k)*p.eval ((shiftedNodes hβ n).value k)=_
  rw [←cosine_spectral_weights_shifted hβ k]
  change appendixPolynomialWeight hβ k*_ * _=_
  ring

private theorem appendix_raw_norm_square (p : ℝ[X]) :
    ‖appendixRawEvaluation hβ n p‖^2=
      ∑ k : Fin (n+1), appendixRawWeight hβ k*|p.eval ((articleNodes β hβ (n+1)).value k)|^2 := by
  rw [←real_inner_self_eq_norm_sq,appendix_raw_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sq_abs]
  ring

/-- The target Gram form and the model coefficient form are the two sampling sums. -/
theorem appendix_gram_coefficient_norms (i : Fin (n+1)) (a : Fin i.val → ℝ) :
    let q := ∑ j : Fin i.val, a j • shiftedModelPolynomial hβ n (appendixEarlierDegree i j)
    a ⬝ᵥ (appendixGramBlock hβ i *ᵥ a)=
      (∑ k : Fin (n+1), appendixRawWeight hβ k*|q.eval ((articleNodes β hβ (n+1)).value k)|^2) ∧
    (∑ j : Fin i.val, (a j)^2)=
      (∑ k : Fin (n+1), appendixPolynomialWeight hβ k*|q.eval ((shiftedNodes hβ n).value k)|^2) := by
  let M := shiftedModelMeasure hβ n
  let p := shiftedModelPolynomial hβ n
  let e := appendixEarlierDegree i
  let Q := ∑ j : Fin i.val, a j • p (e j)
  let v (j : Fin (n+1)) := M.evaluate (p j)
  let E := appendixRawEvaluation hβ n
  let F (j : Fin i.val) := E (p (e j))
  have hVB : Orthonormal ℝ v := M.orthogonalPolynomial_orthonormal
  have hVE : Orthonormal ℝ (fun j : Fin i.val => v (e j)) :=
    hVB.comp (fun j => e j) (by intro j k h; exact Fin.ext (congrArg (fun l : Fin (n+1) => l.val) h))
  have hNorm : ‖M.evaluate Q‖^2=∑ j : Fin i.val, (a j)^2 := by
    rw [←real_inner_self_eq_norm_sq]
    change inner ℝ (M.evaluation Q) (M.evaluation Q)=_
    simp only [Q,map_sum,map_smul]
    change inner ℝ (∑ j, a j • v (e j)) (∑ j, a j • v (e j))=_
    rw [sum_inner]
    simp_rw [real_inner_smul_left]
    exact Finset.sum_congr rfl fun j _ => by rw [hVE.inner_right_fintype, sq]
  have hGram : a ⬝ᵥ (appendixGramBlock hβ i *ᵥ a)=‖E Q‖^2 := by
    rw [appendix_gram_block_eq,←real_inner_self_eq_norm_sq]
    change a ⬝ᵥ (Matrix.gram ℝ F *ᵥ a)=inner ℝ (E Q) (E Q)
    have hStar : star a=a := by ext j; exact star_trivial _
    change _=inner ℝ ((appendixRawEvaluation hβ n) Q) ((appendixRawEvaluation hβ n) Q)
    simp only [Q,map_sum,map_smul]
    change _=inner ℝ (∑ j, a j • F j) (∑ j, a j • F j)
    exact hStar ▸ Matrix.star_dotProduct_gram_mulVec F a a
  exact ⟨hGram.trans (appendix_raw_norm_square hβ Q),hNorm.symm.trans (appendix_model_norm_square hβ Q)⟩

/-- A sampling estimate for the concrete measures gives a lower bound on
the leading Gram block and the residual normalization. -/
theorem appendix_gram_lower_from_sampling (i : Fin (n+1)) {C : ℝ} (hC : 0<C)
    (hSampling : ∀ p : ℝ[X], p.natDegree ≤ i.val →
      (∑ k : Fin (n+1), appendixPolynomialWeight hβ k*|p.eval ((shiftedNodes hβ n).value k)|^2)≤
        C*(∑ k : Fin (n+1), appendixRawWeight hβ k*|p.eval ((articleNodes β hβ (n+1)).value k)|^2)) :
    (∀ x : Fin i.val → ℝ, C⁻¹*(∑ j, (x j)^2)≤x ⬝ᵥ (appendixGramBlock hβ i *ᵥ x)) ∧
      C⁻¹≤appendixGramSigma hβ i := by
  let M := shiftedModelMeasure hβ n
  let p := shiftedModelPolynomial hβ n
  let e := appendixEarlierDegree i
  let v (j : Fin (n+1)) := M.evaluate (p j)
  let E := appendixRawEvaluation hβ n
  have hVB : Orthonormal ℝ v := M.orthogonalPolynomial_orthonormal
  have hDeg (j : Fin (n+1)) : (p j).natDegree=j.val := (M.orthogonalPolynomial_degree j).1
  have hCompare (Q : ℝ[X]) (hQ : Q.natDegree ≤ i.val) :
      ‖M.evaluate Q‖^2≤C*‖E Q‖^2 := by
    rw [appendix_model_norm_square,appendix_raw_norm_square]
    exact hSampling Q hQ
  constructor
  · intro x
    let Q := ∑ j : Fin i.val, x j • p (e j)
    have hD : Q.natDegree ≤ i.val := by
      refine (natDegree_sum_le ..).trans (Finset.sup_le fun j _ => ?_)
      exact (natDegree_smul_le ..).trans (by rw [hDeg]; exact j.isLt.le)
    obtain ⟨hGram,hNorm⟩ := appendix_gram_coefficient_norms hβ i x
    have h := hSampling Q hD
    rw [hNorm,hGram,←div_eq_inv_mul]
    exact (div_le_iff₀ hC).mpr (h.trans_eq (mul_comm _ _))
  · let R := appendixProjectionResidual hβ i
    have hD : R.natDegree=i.val := (appendix_residual_degree hβ i).1
    have hI : inner ℝ (M.evaluate R) (v i)=1 := by
      change inner ℝ (M.evaluation (p i-∑ j : Fin i.val, appendixProjectionRow hβ i j • p (e j))) (v i)=1
      rw [map_sub,map_sum,inner_sub_left,sum_inner]
      simp only [map_smul,real_inner_smul_left]
      change inner ℝ (v i) (v i)-(∑ j : Fin i.val, appendixProjectionRow hβ i j*inner ℝ (v (e j)) (v i))=1
      have hv := orthonormal_iff_ite.mp hVB
      rw [hv,ite_eq_left rfl]
      refine sub_eq_self.mpr (Finset.sum_eq_zero fun j _ => ?_)
      rw [hv,ite_eq_right (show e j≠i from fun h => j.isLt.ne (congrArg (fun u : Fin (n+1) => u.val) h)),mul_zero]
    have hUnit : ‖v i‖=1 := hVB.norm_eq_one i
    have hOne : 1≤‖M.evaluate R‖ := by
      have h := abs_real_inner_le_norm (M.evaluate R) (v i)
      simpa only [hI,hUnit,abs_one,mul_one] using h
    have hSq : 1≤‖M.evaluate R‖^2 :=
      (pow_le_pow_left₀ zero_le_one hOne 2).trans_eq' (one_pow 2)
    rw [appendix_sigma_eq_norm,←one_div]
    change 1/C≤‖E R‖^2
    exact (div_le_iff₀ hC).mpr (hSq.trans ((hCompare R hD.le).trans_eq (mul_comm _ _)))

end
end PersymmetricExtremals
