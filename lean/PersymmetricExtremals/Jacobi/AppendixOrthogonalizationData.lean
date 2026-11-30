import PersymmetricExtremals.Jacobi.AppendixGramEntryBounds

namespace PersymmetricExtremals

open Polynomial Matrix InnerProductSpace PersymmetricExtremals.Finite.CosineModel
open scoped InnerProductSpace
noncomputable section

variable {β : ℝ} (hβ : -1<β) {n : ℕ}

/-- The unnormalized comparison weights of A.5. -/
def appendixRawWeight (k : Fin (n+1)) : ℝ :=
  appendixPolynomialWeight hβ k*(shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) k

/-- The concrete probability measure of the persymmetric Jacobi chain. -/
def appendixTargetMeasure (n : ℕ) : Finite.DiscreteMeasure (n+1) :=
  let S := articleNodes β hβ (n+1)
  S.measure S.persymmetricWeights

/-- The total mass of the unnormalized comparison weights. -/
def appendixRawMass (n : ℕ) : ℝ := ∑ k : Fin (n+1), appendixRawWeight hβ k

theorem appendix_raw_weight_pos (k : Fin (n+1)) : 0<appendixRawWeight hβ k := by
  unfold appendixRawWeight appendixPolynomialWeight
  rw [(shiftedNodes hβ n).gapRatio_eq]
  exact mul_pos ((Finite.spectralWeights _ (betaModelFiber hβ n)).property.1 k)
    (div_pos ((shiftedNodes hβ n).gapProduct_pos k) ((articleNodes β hβ (n+1)).gapProduct_pos k))

theorem appendix_raw_mass_pos (n : ℕ) : 0<appendixRawMass hβ n :=
  Finset.sum_pos (fun k _ => appendix_raw_weight_pos hβ k) Finset.univ_nonempty

theorem appendix_target_measure_weight (k : Fin (n+1)) :
    (appendixTargetMeasure hβ n).weight k=(appendixRawMass hβ n)⁻¹*appendixRawWeight hβ k := by
  let S₀ := shiftedNodes hβ n
  let S := articleNodes β hβ (n+1)
  have h (k : Fin (n+1)) : appendixRawWeight hβ k=S₀.reweightedGap S k := by
    have H := Finite.symmetric_weights S₀ (shiftedModelFiber hβ n) (shiftedModel_persymmetric hβ)
    unfold appendixRawWeight Finite.Nodes.reweightedGap appendixPolynomialWeight
    rw [cosine_spectral_weights_shifted hβ k,H]
  change S.persymmetricWeights.val k=(∑ j : Fin (n+1), appendixRawWeight hβ j)⁻¹*appendixRawWeight hβ k
  simp_rw [h]
  exact S₀.persymmetricWeights_gapRatio S k

/-- Weighted evaluation in the unnormalized comparison measure. -/
def appendixRawEvaluation (n : ℕ) : ℝ[X] →ₗ[ℝ] EuclideanSpace ℝ (Fin (n+1)) :=
  Real.sqrt (appendixRawMass hβ n) • (appendixTargetMeasure hβ n).evaluation

theorem appendix_raw_inner (p q : ℝ[X]) :
    inner ℝ (appendixRawEvaluation hβ n p) (appendixRawEvaluation hβ n q)=
      ∑ k : Fin (n+1), appendixRawWeight hβ k*
        p.eval ((articleNodes β hβ (n+1)).value k)*q.eval ((articleNodes β hβ (n+1)).value k) := by
  let M := appendixTargetMeasure hβ n
  let Z := appendixRawMass hβ n
  have hZ : 0<Z := appendix_raw_mass_pos hβ n
  change inner ℝ (Real.sqrt Z • M.evaluate p) (Real.sqrt Z • M.evaluate q)=_
  rw [real_inner_smul_left,real_inner_smul_right,←mul_assoc,←pow_two,Real.sq_sqrt hZ.le,
    M.inner_evaluate,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change Z*((M.weight k)*p.eval (M.node k)*q.eval (M.node k))=_
  have H : M.weight k=Z⁻¹*appendixRawWeight hβ k := appendix_target_measure_weight hβ k
  rw [H]
  change Z*(Z⁻¹*appendixRawWeight hβ k*p.eval (M.node k)*q.eval (M.node k))=
    appendixRawWeight hβ k*p.eval (M.node k)*q.eval (M.node k)
  field_simp [hZ.ne']

/-- The natural inclusion of the earlier degree indices. -/
def appendixEarlierDegree (i : Fin (n+1)) (j : Fin i.val) : Fin (n+1) :=
  ⟨j.val,j.isLt.trans i.isLt⟩

private theorem earlier_degree_injective (i : Fin (n+1)) : Function.Injective (appendixEarlierDegree i) := by
  intro j k h
  exact Fin.ext (congrArg (fun k : Fin (n+1) => k.val) h)

/-- The leading Gram block (M_i). -/
def appendixGramBlock (i : Fin (n+1)) : Matrix (Fin i.val) (Fin i.val) ℝ :=
  1+Matrix.of fun j k => appendixGramError hβ (appendixEarlierDegree i j) (appendixEarlierDegree i k)

/-- The row of cross entries (X_{i,<}). -/
def appendixGramRow (i : Fin (n+1)) (j : Fin i.val) : ℝ :=
  appendixGramError hβ i (appendixEarlierDegree i j)

/-- The coefficients of the raw orthogonal projection onto the earlier degrees. -/
def appendixProjectionRow (i : Fin (n+1)) : Fin i.val → ℝ :=
  appendixGramRow hβ i ᵥ* (appendixGramBlock hβ i)⁻¹

/-- The Schur complement giving the squared residual norm. -/
def appendixGramSigma (i : Fin (n+1)) : ℝ :=
  1+appendixGramError hβ i i-appendixProjectionRow hβ i ⬝ᵥ appendixGramRow hβ i

/-- The residual polynomial after the projection. -/
def appendixProjectionResidual (i : Fin (n+1)) : ℝ[X] :=
  shiftedModelPolynomial hβ n i-
    ∑ j : Fin i.val, appendixProjectionRow hβ i j •
      shiftedModelPolynomial hβ n (appendixEarlierDegree i j)

/-- The polynomial normalized in the unnormalized measure of A.5. -/
def appendixRawOrthonormalPolynomial (i : Fin (n+1)) : ℝ[X] :=
  (Real.sqrt (appendixGramSigma hβ i))⁻¹ • appendixProjectionResidual hβ i

private def appendixRawModelVector (i : Fin (n+1)) : EuclideanSpace ℝ (Fin (n+1)) :=
  appendixRawEvaluation hβ n (shiftedModelPolynomial hβ n i)

private theorem appendix_gram_raw (i j : Fin (n+1)) :
    appendixGramError hβ i j=
      inner ℝ (appendixRawModelVector hβ i) (appendixRawModelVector hβ j)-(if i=j then 1 else 0) := by
  unfold appendixRawModelVector
  rw [appendix_raw_inner]
  rfl

theorem appendix_gram_error_symm (i j : Fin (n+1)) :
    appendixGramError hβ i j=appendixGramError hβ j i := by
  rw [appendix_gram_raw,appendix_gram_raw,
    real_inner_comm (appendixRawModelVector hβ j) (appendixRawModelVector hβ i)]
  simp only [eq_comm]

private theorem appendix_raw_model_linearIndependent (n : ℕ) :
    LinearIndependent ℝ (appendixRawModelVector hβ (n := n)) := by
  let M := appendixTargetMeasure hβ n
  let M₀ := shiftedModelMeasure hβ n
  let p := shiftedModelPolynomial hβ n
  let s := Real.sqrt (appendixRawMass hβ n)
  have hs : 0<s := Real.sqrt_pos.mpr (appendix_raw_mass_pos hβ n)
  have hf := M.evaluate_linearIndependent p (fun j => (M₀.orthogonalPolynomial_degree j).1)
    (fun j => (M₀.orthogonalPolynomial_degree j).2.ne')
  let u : ℝˣ := Units.mk0 s hs.ne'
  change LinearIndependent ℝ (fun i => s • M.evaluate (p i))
  convert hf.units_smul (fun _ => u) using 1
  funext i
  change s • M.evaluate (p i) = u • M.evaluate (p i)
  rw [Units.smul_def]
  rfl

theorem appendix_gram_block_eq (i : Fin (n+1)) :
    appendixGramBlock hβ i=Matrix.gram ℝ
      (fun j => appendixRawModelVector hβ (appendixEarlierDegree i j)) := by
  ext j k
  have he : appendixEarlierDegree i j=appendixEarlierDegree i k ↔ j=k :=
    (earlier_degree_injective i).eq_iff
  simp only [appendixGramBlock,Matrix.add_apply,Matrix.one_apply,Matrix.of_apply,appendix_gram_raw,
    Matrix.gram_apply,he]
  ring

theorem appendix_gram_block_posDef (i : Fin (n+1)) : (appendixGramBlock hβ i).PosDef := by
  rw [appendix_gram_block_eq]
  exact Matrix.posDef_gram_of_linearIndependent
    ((appendix_raw_model_linearIndependent hβ n).comp _ (earlier_degree_injective i))

private theorem appendix_gram_row_eq (i : Fin (n+1)) (j : Fin i.val) :
    appendixGramRow hβ i j=inner ℝ (appendixRawModelVector hβ i)
      (appendixRawModelVector hβ (appendixEarlierDegree i j)) := by
  have hne : i≠appendixEarlierDegree i j := by intro h; have hval := congrArg Fin.val h; exact j.isLt.ne' hval
  simp only [appendixGramRow,appendix_gram_raw,ite_eq_right hne,sub_zero]

private theorem appendix_projection_row_mul (i : Fin (n+1)) :
    appendixProjectionRow hβ i ᵥ* appendixGramBlock hβ i=appendixGramRow hβ i := by
  have hU : IsUnit (appendixGramBlock hβ i).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (appendix_gram_block_posDef hβ i).isUnit
  rw [appendixProjectionRow,Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ hU,Matrix.vecMul_one]

private theorem appendix_evaluate_residual (i : Fin (n+1)) :
    appendixRawEvaluation hβ n (appendixProjectionResidual hβ i)=
      appendixRawModelVector hβ i-
        ∑ j : Fin i.val, appendixProjectionRow hβ i j •
          appendixRawModelVector hβ (appendixEarlierDegree i j) := by
  simp only [appendixProjectionResidual,appendixRawModelVector,map_sub,map_sum,map_smul]

theorem appendix_residual_inner_zero (i : Fin (n+1)) (j : Fin i.val) :
    inner ℝ (appendixRawEvaluation hβ n (appendixProjectionResidual hβ i))
      (appendixRawModelVector hβ (appendixEarlierDegree i j))=0 := by
  rw [appendix_evaluate_residual,inner_sub_left,sum_inner]
  simp only [real_inner_smul_left,←appendix_gram_row_eq]
  have h := congrFun (appendix_projection_row_mul hβ i) j
  change (∑ k, appendixProjectionRow hβ i k*appendixGramBlock hβ i k j)=appendixGramRow hβ i j at h
  simp only [appendix_gram_block_eq,Matrix.gram_apply] at h
  exact sub_eq_zero.mpr h.symm

theorem appendix_sigma_eq_norm (i : Fin (n+1)) :
    appendixGramSigma hβ i=‖appendixRawEvaluation hβ n (appendixProjectionResidual hβ i)‖^2 := by
  let E := appendixRawEvaluation hβ n (appendixProjectionResidual hβ i)
  rw [←real_inner_self_eq_norm_sq]
  have h (j : Fin i.val) : inner ℝ E (appendixRawModelVector hβ (appendixEarlierDegree i j))=0 :=
    appendix_residual_inner_zero hβ i j
  calc
    _ = inner ℝ E (appendixRawModelVector hβ i) := by
      dsimp only [E]
      rw [appendix_evaluate_residual,inner_sub_left,sum_inner]
      simp only [real_inner_smul_left,real_inner_comm (appendixRawModelVector hβ i)
        (appendixRawModelVector hβ (appendixEarlierDegree i _)),←appendix_gram_row_eq]
      unfold appendixGramSigma
      rw [appendix_gram_raw,ite_eq_left rfl]
      unfold dotProduct
      ring
    _ = inner ℝ E E := by
      have hE : E=appendixRawModelVector hβ i-∑ j : Fin i.val,
          appendixProjectionRow hβ i j • appendixRawModelVector hβ (appendixEarlierDegree i j) :=
        appendix_evaluate_residual hβ i
      refine Eq.trans ?_ (congrArg (inner ℝ E) hE.symm)
      rw [inner_sub_right,inner_sum]
      simp only [real_inner_smul_right,h,mul_zero,Finset.sum_const_zero,sub_zero]

theorem appendix_residual_degree (i : Fin (n+1)) :
    (appendixProjectionResidual hβ i).natDegree=i.val ∧
      0<(appendixProjectionResidual hβ i).leadingCoeff := by
  let p := shiftedModelPolynomial hβ n
  let M := shiftedModelMeasure hβ n
  let R := appendixProjectionResidual hβ i
  have hDegrees (j : Fin (n+1)) : (p j).natDegree=j.val := (M.orthogonalPolynomial_degree j).1
  have hLeading : 0<(p i).leadingCoeff := (M.orthogonalPolynomial_degree i).2
  let Q := ∑ j : Fin i.val, appendixProjectionRow hβ i j • p (appendixEarlierDegree i j)
  have hQ : Q.natDegree ≤ i.val := by
    refine (natDegree_sum_le ..).trans (Finset.sup_le fun j _ => ?_)
    exact (natDegree_smul_le ..).trans (by rw [hDegrees]; exact j.isLt.le)
  have hQC : Q.coeff i.val=0 := by
    dsimp only [Q]
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_smul,coeff_eq_zero_of_natDegree_lt (by rw [hDegrees]; exact j.isLt),smul_zero]
  have hRC : 0<R.coeff i.val := by
    change 0<(p i-Q).coeff i.val
    rw [coeff_sub,hQC,sub_zero]
    rwa [←hDegrees i,coeff_natDegree]
  have hD : R.natDegree=i.val :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_sub_le ..).trans (max_le (hDegrees i).le hQ)) hRC.ne'
  exact ⟨hD,by rw [leadingCoeff,hD]; exact hRC⟩

theorem appendix_sigma_pos (i : Fin (n+1)) : 0<appendixGramSigma hβ i := by
  let R := appendixProjectionResidual hβ i
  let M := appendixTargetMeasure hβ n
  have hZ := appendix_raw_mass_pos hβ n
  rw [appendix_sigma_eq_norm]
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro h
  change Real.sqrt (appendixRawMass hβ n) • M.evaluate R=0 at h
  have hE := (smul_eq_zero.mp h).resolve_left (Real.sqrt_pos.mpr hZ).ne'
  have hR := M.evaluate_eq_zero ((appendix_residual_degree hβ i).1.trans_lt i.isLt) hE
  have H : 0<(appendixProjectionResidual hβ i).leadingCoeff := (appendix_residual_degree hβ i).2
  rw [hR,leadingCoeff_zero] at H
  exact (lt_irrefl 0) H

theorem appendix_raw_polynomial_degree (i : Fin (n+1)) :
    (appendixRawOrthonormalPolynomial hβ i).natDegree=i.val ∧
      0<(appendixRawOrthonormalPolynomial hβ i).leadingCoeff := by
  let s := (Real.sqrt (appendixGramSigma hβ i))⁻¹
  let P := appendixProjectionResidual hβ i
  have hs : 0<s := inv_pos_of_pos (Real.sqrt_pos.mpr (appendix_sigma_pos hβ i))
  obtain ⟨hD,hL⟩ := appendix_residual_degree hβ i
  change (s • P).natDegree=i.val ∧ 0<(s • P).leadingCoeff
  rw [smul_eq_C_mul,natDegree_C_mul hs.ne',leadingCoeff_mul,leadingCoeff_C]
  exact ⟨hD,mul_pos hs hL⟩

private theorem appendix_raw_residual_orthogonal (i j : Fin (n+1)) (hij : i<j) :
    inner ℝ (appendixRawEvaluation hβ n (appendixProjectionResidual hβ j))
      (appendixRawEvaluation hβ n (appendixProjectionResidual hβ i))=0 := by
  let E := appendixRawEvaluation hβ n (appendixProjectionResidual hβ j)
  let ii : Fin j.val := ⟨i.val,hij⟩
  have hi : appendixEarlierDegree j ii=i := rfl
  have hZero (k : Fin i.val) :
      inner ℝ E (appendixRawModelVector hβ (appendixEarlierDegree i k))=0 := by
    let kk : Fin j.val := ⟨k.val,k.isLt.trans hij⟩
    exact appendix_residual_inner_zero hβ j kk
  have hzi : inner ℝ E (appendixRawModelVector hβ i)=0 := by
    rw [←hi]
    exact appendix_residual_inner_zero hβ j ii
  change inner ℝ E (appendixRawEvaluation hβ n (appendixProjectionResidual hβ i))=0
  rw [appendix_evaluate_residual,inner_sub_right,inner_sum]
  simp only [real_inner_smul_right,hZero,hzi,mul_zero,Finset.sum_const_zero,sub_zero]

/-- The exact normalized projections are orthonormal for the unnormalized weights. -/
theorem appendix_raw_polynomials_orthonormal (n : ℕ) :
    Orthonormal ℝ (fun i : Fin (n+1) => appendixRawEvaluation hβ n (appendixRawOrthonormalPolynomial hβ i)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  let e (k : Fin (n+1)) := appendixRawEvaluation hβ n (appendixProjectionResidual hβ k)
  let s (k : Fin (n+1)) := (Real.sqrt (appendixGramSigma hβ k))⁻¹
  have hE (k : Fin (n+1)) :
      appendixRawEvaluation hβ n (appendixRawOrthonormalPolynomial hβ k)=s k • e k := by
    exact map_smul (appendixRawEvaluation hβ n) _ _
  rw [hE,hE,real_inner_smul_left,real_inner_smul_right]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h : inner ℝ (e j) (e i)=0 := appendix_raw_residual_orthogonal hβ i j hij
    rw [real_inner_comm (e j) (e i),h,mul_zero,mul_zero,ite_eq_right hij.ne]
  · have hS : inner ℝ (e i) (e i)=appendixGramSigma hβ i := by
      rw [real_inner_self_eq_norm_sq]
      exact (appendix_sigma_eq_norm hβ i).symm
    have hs : 0<appendixGramSigma hβ i := appendix_sigma_pos hβ i
    rw [hS,←mul_assoc,←pow_two,ite_eq_left rfl]
    dsimp only [s]
    rw [inv_pow,Real.sq_sqrt hs.le,inv_mul_cancel₀ hs.ne']
  · have h : inner ℝ (e i) (e j)=0 := appendix_raw_residual_orthogonal hβ j i hji
    rw [h,mul_zero,mul_zero,ite_eq_right hji.ne']

end
end PersymmetricExtremals
