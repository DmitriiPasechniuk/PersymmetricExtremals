import PersymmetricExtremals.Jacobi.AppendixOrthogonalizationData
import Mathlib.Algebra.Polynomial.Sequence

namespace PersymmetricExtremals

open Polynomial Real Set InnerProductSpace PersymmetricExtremals.Finite.CosineModel
open scoped InnerProductSpace
noncomputable section

variable {β : ℝ} (hβ : -1<β) {n : ℕ}

/-- The exact residual of the article is orthogonal to every polynomial of earlier degree. -/
theorem appendix_residual_orthogonal_lower (i : Fin (n+1)) (q : ℝ[X])
    (hq : q.natDegree < i.val) :
    inner ℝ (appendixRawEvaluation hβ n (appendixProjectionResidual hβ i))
      (appendixRawEvaluation hβ n q)=0 := by
  let M := shiftedModelMeasure hβ n
  let p := shiftedModelPolynomial hβ n
  let E := appendixRawEvaluation hβ n
  let R := appendixProjectionResidual hβ i
  let f (j : ℕ) := if h : j<n+1 then p ⟨j,h⟩ else X^j
  have hDeg (j : ℕ) : (f j).degree=j := by
    dsimp only [f]
    split_ifs with hj
    · have H := M.orthogonalPolynomial_degree ⟨j,hj⟩
      have hP : p ⟨j,hj⟩≠0 := leadingCoeff_ne_zero.mp H.2.ne'
      rw [degree_eq_natDegree hP]
      exact_mod_cast H.1
    · exact degree_X_pow j
  let S : Polynomial.Sequence ℝ := ⟨f,hDeg⟩
  let L : ℝ[X] →ₗ[ℝ] ℝ := (innerSL ℝ (E R)).toLinearMap.comp E
  have hV (j : ℕ) (hj : j < i.val) : S j=p (appendixEarlierDegree i ⟨j,hj⟩) := by
    change f j=_
    exact dite_eq_left (hj.trans i.isLt)
  have hUnit (j : ℕ) (hj : j < i.val) : IsUnit (S j).leadingCoeff := by
    rw [hV j hj]
    exact isUnit_iff_ne_zero.mpr (M.orthogonalPolynomial_degree _).2.ne'
  have hTest : q∈Submodule.span ℝ (S '' Iio i.val) := by
    rw [S.span_degreeLT hUnit,mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hq)
  have hAll : Submodule.span ℝ (S '' Iio i.val)≤LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have hJ : j < i.val := hj
    change S j ∈ LinearMap.ker L
    rw [hV j hJ]
    exact LinearMap.mem_ker.mpr (appendix_residual_inner_zero hβ i ⟨j,hJ⟩)
  exact hAll hTest

/-- The normalized orthogonalization formula matches the probability measure. -/
theorem appendix_canonical_orthonormal_polynomial (i : Fin (n+1)) :
    (appendixTargetMeasure hβ n).orthogonalPolynomial i=
      (sqrt ((appendixRawMass hβ n)⁻¹))⁻¹ • appendixRawOrthonormalPolynomial hβ i := by
  let M := appendixTargetMeasure hβ n
  let s := sqrt (appendixRawMass hβ n)
  let R := appendixProjectionResidual hβ i
  let r := (sqrt (appendixGramSigma hβ i))⁻¹
  let P := appendixRawOrthonormalPolynomial hβ i
  let Q := s • P
  let v := M.evaluate Q
  let B := M.polynomialBasis
  let c := B.repr v i
  have hs : 0<s := sqrt_pos.mpr (appendix_raw_mass_pos hβ n)
  have hP := appendix_raw_polynomial_degree hβ i
  have hQ : Q.natDegree=i.val ∧ 0<Q.leadingCoeff := by
    change (s • P).natDegree=i.val ∧ 0<(s • P).leadingCoeff
    rw [smul_eq_C_mul,natDegree_C_mul hs.ne',leadingCoeff_mul,leadingCoeff_C]
    exact ⟨hP.1,mul_pos hs hP.2⟩
  have hE (p : ℝ[X]) : appendixRawEvaluation hβ n p=s • M.evaluate p := rfl
  have hv : v=appendixRawEvaluation hβ n P := (map_smul M.evaluation s P).trans (hE P).symm
  have hvNorm : ‖v‖=1 := by
    rw [hv]
    exact (appendix_raw_polynomials_orthonormal hβ n).norm_eq_one i
  have hLo (q : ℝ[X]) (hq : q.natDegree < i.val) : inner ℝ v (M.evaluate q)=0 := by
    have H := appendix_residual_orthogonal_lower hβ i q hq
    have hS : v=r • appendixRawEvaluation hβ n R := by
      rw [hv]
      exact map_smul (appendixRawEvaluation hβ n) r R
    rw [hE q,real_inner_smul_right] at H
    rw [hS,real_inner_smul_left,(mul_eq_zero.mp H).resolve_left hs.ne',mul_zero]
  have hRep (j : Fin (n+1)) (hji : j≠i) : B.repr v j=0 := by
    rw [OrthonormalBasis.repr_apply_apply]
    rcases lt_or_gt_of_ne hji with hj | hj
    · change inner ℝ (M.polynomialBasis j) v=0
      rw [←M.evaluate_orthogonalPolynomial,real_inner_comm]
      exact hLo _ ((M.orthogonalPolynomial_degree j).1.trans_lt hj)
    · exact M.polynomialBasis_orthogonal_lower (hQ.1.trans_lt hj)
  have hV : v=c • B i := by
    apply B.repr.injective
    apply PiLp.ext
    intro j
    rw [map_smul,OrthonormalBasis.repr_self]
    by_cases hj : j=i
    · subst j
      simp [c]
    · rw [hRep j hj]
      simp [hj]
  have hcAbs : |c|=1 := by
    rw [hV,norm_smul,Real.norm_eq_abs,B.orthonormal.norm_eq_one,mul_one] at hvNorm
    exact hvNorm
  let A := M.orthogonalPolynomial i
  have hPoly : Q=c • A := M.evaluate_injective (hQ.1.trans_lt i.isLt)
    ((natDegree_smul_le ..).trans_lt ((M.orthogonalPolynomial_degree i).1.trans_lt i.isLt)) (by
      rw [show M.evaluate (c • A)=c • M.evaluate A from map_smul M.evaluation c A,
        show M.evaluate A=B i from M.evaluate_orthogonalPolynomial i]
      exact hV)
  have hcPos : 0<c := by
    have hA := (M.orthogonalPolynomial_degree i).2
    have hL := hQ.2
    rw [hPoly,smul_eq_C_mul,leadingCoeff_mul,leadingCoeff_C] at hL
    exact pos_of_mul_pos_left hL hA.le
  have hc : c=1 := (abs_of_pos hcPos).symm.trans hcAbs
  rw [hc,one_smul] at hPoly
  rw [sqrt_inv,inv_inv]
  exact hPoly.symm

end
end PersymmetricExtremals
