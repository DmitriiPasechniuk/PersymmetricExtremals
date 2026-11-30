import PersymmetricExtremals.Jacobi.AppendixPolynomialBounds
import PersymmetricExtremals.Jacobi.AppendixWeightNormalizationRate
import Mathlib.Analysis.Calculus.MeanValue

namespace PersymmetricExtremals

open Real Set Polynomial PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The (X_{ij}) in the orthogonalization argument. -/
def appendixGramError {β : ℝ} (hβ : -1<β) {n : ℕ} (i j : Fin (n+1)) : ℝ :=
  let S₀ := shiftedNodes hβ n
  let S := articleNodes β hβ (n+1)
  let W (k : Fin (n+1)) := appendixPolynomialWeight hβ k*S₀.gapRatio S k
  let p := shiftedModelPolynomial hβ n
  (∑ k : Fin (n+1), W k*(p i).eval (S.value k)*(p j).eval (S.value k))-
    (if i=j then 1 else 0)

/-- Comparison polynomials are orthonormal in the model weights at the model nodes. -/
theorem appendix_model_orthonormality {β : ℝ} (hβ : -1<β) {n : ℕ} (i j : Fin (n+1)) :
    let S₀ := shiftedNodes hβ n
    let p := shiftedModelPolynomial hβ n
    (∑ k : Fin (n+1), appendixPolynomialWeight hβ k*(p i).eval (S₀.value k)*(p j).eval (S₀.value k))=
      (if i=j then 1 else 0) := by
  let M := shiftedModelMeasure hβ n
  let S₀ := shiftedNodes hβ n
  let p := shiftedModelPolynomial hβ n
  have H := orthonormal_iff_ite.mp M.orthogonalPolynomial_orthonormal i j
  rw [M.inner_evaluate] at H
  change (∑ k : Fin (n+1), appendixPolynomialWeight hβ k*(p i).eval (S₀.value k)*(p j).eval (S₀.value k))=_
  calc
    _ = ∑ k : Fin (n+1), M.weight k*(p i).eval (S₀.value k)*(p j).eval (S₀.value k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      change (Finite.spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).val k*_*_=
        (Finite.spectralWeights S₀ (shiftedModelFiber hβ n)).val k*_*_
      rw [cosine_spectral_weights_shifted hβ k]
    _ = _ := H

/-- The normalized polynomial variation between the two corresponding nodes. -/
theorem appendix_model_segment_difference {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ m : Fin (n+1), (m.val:ℝ)≤((n:ℝ)+1)/2+1 →
      ∀ i : Fin (n+1),
      let N := (n:ℝ)+1
      let S₀ := shiftedNodes hβ n
      let S := articleNodes β hβ (n+1)
      let P := shiftedModelPolynomial hβ n m
      let s := sqrt (N*appendixPolynomialWeight hβ i)
      |s*P.eval (S.value i)-s*P.eval (S₀.value i)|≤
        C/((appendixPairEdgeIndex i:ℝ)*(appendixFarIndex i:ℝ)) := by
  obtain ⟨A,hA,hP⟩ := appendix_polynomial_segment_bounds hβ
  obtain ⟨B,hB,hNode⟩ := appendix_node_error hβ
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro n m hm i
  let N := (n:ℝ)+1
  let P := shiftedModelPolynomial hβ n m
  let x := (shiftedNodes hβ n).value i
  let y := (articleNodes β hβ (n+1)).value i
  let r := sqrt (N*appendixPolynomialWeight hβ i)
  let κ := (appendixPairEdgeIndex i:ℝ)
  let F := (appendixFarIndex i:ℝ)
  let f (t : ℝ) := r*P.eval t
  let d (t : ℝ) := r*P.derivative.eval t
  let I := uIcc x y
  have hD (t : ℝ) (ht : t∈I) : HasDerivWithinAt f (d t) I t :=
    ((P.hasDerivAt t).const_mul r).hasDerivWithinAt
  have hBd (t : ℝ) (ht : t∈I) : ‖d t‖≤A*N^2/κ := by
    rw [Real.norm_eq_abs,show d t=r*P.derivative.eval t from rfl,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (hP n m hm i t ht).2
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hBd
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  change |f y-f x|≤(A*B)/(κ*F)
  calc
    _ ≤ (A*N^2/κ)*|y-x| := h
    _ = (A/κ)*(N^2*|y-x|) := by ring
    _ ≤ (A/κ)*(B/F) := mul_le_mul_of_nonneg_left (hNode n i) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

private theorem abs_product_sub {a b c d : ℝ} : |a*b-c*d|≤|a-c| *|b|+|c| *|b-d| := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul])

/-- The uniform entry bound in A.12, as a consequence of (A.9), (A.15), and (A.17). -/
theorem appendix_gram_entry_bound {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i j : Fin (n+1),
      (i.val:ℝ)≤((n:ℝ)+1)/2+1 → (j.val:ℝ)≤((n:ℝ)+1)/2+1 →
      |appendixGramError hβ i j|≤C/((n:ℝ)+1) := by
  obtain ⟨A,hA,hValues⟩ := appendix_polynomial_segment_bounds hβ
  obtain ⟨B,hB,hDiff⟩ := appendix_model_segment_difference hβ
  obtain ⟨D,hD,hWeight⟩ := appendix_gap_ratio_sub_one_far hβ
  obtain ⟨K,hK,hSums⟩ := appendix_weight_rate_sum
  let L := D*A^2
  let U := (2*A*B)/log 2
  let C := L*K+U*(2*K)
  have hLog : 0<log 2 := log_pos (by norm_num)
  have hL : 0<L := by dsimp only [L]; positivity
  have hU : 0<U := by dsimp only [U]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n i j hi hj
  let N := (n:ℝ)+1
  let S₀ := shiftedNodes hβ n
  let S := articleNodes β hβ (n+1)
  let x (k : Fin (n+1)) := S₀.value k
  let y (k : Fin (n+1)) := S.value k
  let p := shiftedModelPolynomial hβ n
  let w (k : Fin (n+1)) := appendixPolynomialWeight hβ k
  let θ (k : Fin (n+1)) := S₀.gapRatio S k
  let r (k : Fin (n+1)) := sqrt (N*w k)
  let P (m k : Fin (n+1)) (t : ℝ) := r k*(p m).eval t
  let E (k : Fin (n+1)) := (θ k-1)*P i k (y k)*P j k (y k)+
    (P i k (y k)*P j k (y k)-P i k (x k)*P j k (x k))
  have hN : 0<N := by dsimp only [N]; positivity
  have hw (k : Fin (n+1)) : 0<w k :=
    (Finite.spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).property.1 k
  have hForm : N*appendixGramError hβ i j=∑ k : Fin (n+1), E k := by
    have H := appendix_model_orthonormality hβ i j
    change (∑ k : Fin (n+1), w k*(p i).eval (x k)*(p j).eval (x k))=
      (if i=j then 1 else 0) at H
    change N*((∑ k : Fin (n+1), (w k*θ k)*(p i).eval (y k)*(p j).eval (y k))-
      (if i=j then 1 else 0))=_
    rw [← H,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hR : (r k)^2=N*w k := sq_sqrt (mul_nonneg hN.le (hw k).le)
    dsimp only [E,P]
    linear_combination (-(θ k)*(p i).eval (y k)*(p j).eval (y k)+(p i).eval (x k)*(p j).eval (x k))*hR
  have hBound (m : Fin (n+1)) (hm : (m.val:ℝ)≤N/2+1) (k : Fin (n+1))
      (t : ℝ) (ht : t∈uIcc (x k) (y k)) : |P m k t|≤A := by
    rw [show P m k t=r k*(p m).eval t from rfl,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (hValues n m hm k t ht).1
  have hTerm (k : Fin (n+1)) : |E k|≤
      L*appendixWeightRate (appendixFarIndex k)+U*appendixWeightRate (appendixPairEdgeIndex k) := by
    let κ := (appendixPairEdgeIndex k:ℝ)
    let F := (appendixFarIndex k:ℝ)
    have hκ : 0<κ := by dsimp only [κ]; exact_mod_cast appendixPairEdgeIndex_pos k
    have hKF : κ≤F := by dsimp only [κ,F]; exact_mod_cast min_le_right (k.val+1) (appendixFarIndex k)
    have hD₀ (m : Fin (n+1)) (hm : (m.val:ℝ)≤N/2+1) : |P m k (y k)-P m k (x k)|≤B/κ^2 := by
      calc
        _ ≤ B/(κ*F) := hDiff n m hm k
        _ ≤ B/(κ*κ) := div_le_div_of_nonneg_left hB.le (mul_pos hκ hκ)
          (mul_le_mul_of_nonneg_left hKF hκ.le)
        _ = _ := by rw [pow_two]
    have hW : |θ k-1|≤D*appendixWeightRate (appendixFarIndex k) :=
      (hWeight n k).trans_eq (by dsimp only [appendixWeightRate]; ring)
    have hp : |P i k (y k)|≤A := hBound i hi k _ right_mem_uIcc
    have hq : |P j k (y k)|≤A := hBound j hj k _ right_mem_uIcc
    have hp₀ : |P i k (x k)|≤A := hBound i hi k _ left_mem_uIcc
    have hWTerm : |(θ k-1)*P i k (y k)*P j k (y k)|≤L*appendixWeightRate (appendixFarIndex k) := by
      rw [abs_mul,abs_mul]
      refine (mul_le_mul (mul_le_mul hW hp (abs_nonneg _) (mul_nonneg hD.le (appendixWeightRate_nonneg _))) hq (abs_nonneg _) ?_).trans_eq ?_
      · exact mul_nonneg (mul_nonneg hD.le (appendixWeightRate_nonneg _)) hA.le
      · dsimp only [L]
        ring
    have hDP : |P i k (y k)*P j k (y k)-P i k (x k)*P j k (x k)|≤(2*A*B)/κ^2 := by
      refine abs_product_sub.trans ?_
      refine (add_le_add (mul_le_mul (hD₀ i hi) hq (abs_nonneg _) (by positivity))
        (mul_le_mul hp₀ (hD₀ j hj) (abs_nonneg _) hA.le)).trans_eq ?_
      ring
    have hLogK : log 2≤log (2+κ) := log_le_log (by norm_num) (by linarith only [hκ])
    have hDP'' : (2*A*B)/κ^2≤U*appendixWeightRate (appendixPairEdgeIndex k) := by
      change (2*A*B)/κ^2≤U*(log (2+κ)/κ^2)
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      calc
        _ = U*log 2 := by dsimp only [U]; field_simp [hLog.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hLogK hU.le
    exact (abs_add_le _ _).trans (add_le_add hWTerm (hDP.trans hDP''))
  have hOut : |N*appendixGramError hβ i j|≤C := by
    rw [hForm]
    calc
      _ ≤ ∑ k : Fin (n+1), |E k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (n+1), (L*appendixWeightRate (appendixFarIndex k)+
          U*appendixWeightRate (appendixPairEdgeIndex k)) := Finset.sum_le_sum fun k _ => hTerm k
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (hSums n).1 hL.le)
          (mul_le_mul_of_nonneg_left (hSums n).2 hU.le)
  rw [abs_mul,abs_of_pos hN,mul_comm] at hOut
  exact (le_div_iff₀ hN).mpr hOut

end
end PersymmetricExtremals
