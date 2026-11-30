import PersymmetricExtremals.Jacobi.AppendixOrthogonalizationData
import PersymmetricExtremals.Finite.ChristoffelVariational
import Mathlib.Analysis.Calculus.MeanValue

namespace PersymmetricExtremals

open Polynomial Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

private theorem appendix_weight_rate_antitone_of_pos {j k : ℕ} (hj : 0<j) (hjk : j≤k) :
    appendixWeightRate k≤appendixWeightRate j := by
  let x : ℝ := j
  let y : ℝ := k
  have hx : 0<x := by dsimp only [x]; exact_mod_cast hj
  have hxy : x≤y := by dsimp only [x,y]; exact_mod_cast hjk
  have hy : 0<y := hx.trans_le hxy
  have hX : 0<2+x := by positivity
  have hY : 0<2+y := by positivity
  have hLo : x/(2+x)≤log (2+x) := by
    have h := one_sub_inv_le_log_of_pos hX
    have hh : x/(2+x)≤1-(2+x)⁻¹ := by
      rw [inv_eq_one_div]
      apply (div_le_iff₀ hX).mpr
      field_simp [hX.ne']
      linarith only []
    exact hh.trans h
  have hHi : log (2+y)≤log (2+x)+(y-x)/(2+x) := by
    have h := log_le_sub_one_of_pos (div_pos hY hX)
    rw [log_div hY.ne' hX.ne'] at h
    have hh : (2+y)/(2+x)-1=(y-x)/(2+x) := by field_simp [hX.ne']; ring
    rw [hh] at h
    linarith only [h]
  have hLin : log (2+y)≤(y/x)*log (2+x) := by
    calc
      _ ≤ log (2+x)+(y-x)/(2+x) := hHi
      _ = log (2+x)+((y-x)/x)*(x/(2+x)) := by field_simp [hx.ne',hX.ne']
      _ ≤ log (2+x)+((y-x)/x)*log (2+x) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hLo (div_nonneg (sub_nonneg.mpr hxy) hx.le))
      _ = _ := by field_simp [hx.ne']; ring
  have hLog : 0≤log (2+x) := hLo.trans' (div_nonneg hx.le hX.le)
  change log (2+y)/y^2≤log (2+x)/x^2
  calc
    _ ≤ ((y/x)*log (2+x))/y^2 := div_le_div_of_nonneg_right hLin (sq_nonneg _)
    _ = log (2+x)/(y*x) := by field_simp [hy.ne',hx.ne']
    _ ≤ _ := div_le_div_of_nonneg_left hLog (sq_pos_of_pos hx)
      (by simpa only [pow_two] using mul_le_mul_of_nonneg_right hxy hx.le)

/-- The signed excess norm at the k-th spectral node in A.15. -/
def appendixCouplingSquareMassError {β : ℝ} (hβ : -1<β) {n : ℕ} (p : ℝ[X]) (k : Fin (n+1)) : ℝ :=
  let x := (shiftedModelMeasure hβ n).node k
  let y := (appendixTargetMeasure hβ n).node k
  let θ := (shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) k
  appendixPolynomialWeight hβ k*((θ-1)*(p.eval y)^2+(p.eval y)^2-(p.eval x)^2)

/-- A polynomial having the segment bounds of A.12 has model and target squares
whose difference after the exact mass correction is of order N⁻¹. -/
theorem appendix_polynomial_norm_comparison_from_segments {β : ℝ} (hβ : -1<β)
    (A : ℝ) (hA : 0<A) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ p : ℝ[X],
      let M₀ := shiftedModelMeasure hβ n
      let M := appendixTargetMeasure hβ n
      let N := (n:ℝ)+1
      (∀ k : Fin (n+1), ∀ x∈uIcc (M₀.node k) (M.node k),
        let s := sqrt (N*appendixPolynomialWeight hβ k)
        s*|p.eval x|≤A ∧ s*|p.derivative.eval x|≤A*N^2/(appendixPairEdgeIndex k:ℝ)) →
      appendixRawMass hβ n*M.polynomialSquareMass p=M₀.polynomialSquareMass p+
        ∑ k : Fin (n+1), appendixCouplingSquareMassError hβ p k ∧
      (∀ k : Fin (n+1), |appendixCouplingSquareMassError hβ p k|≤
        C*appendixWeightRate (appendixPairEdgeIndex k)/N) ∧
      |appendixRawMass hβ n*M.polynomialSquareMass p-M₀.polynomialSquareMass p|≤C/N := by
  obtain ⟨L,hL,hGap⟩ := appendix_gap_ratio_sub_one_far hβ
  obtain ⟨D,hD,hNodes⟩ := appendix_node_error hβ
  obtain ⟨K,hK,hSums⟩ := appendix_weight_rate_sum
  let B := A^2*L+2*A^2*D/log 2
  let C := B*(1+2*K)
  have hLog : 0<log (2:ℝ) := log_pos (by norm_num)
  have hB : 0<B := by dsimp only [B]; positivity
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro n p
  dsimp only
  intro hSeg
  let M₀ := shiftedModelMeasure hβ n
  let M := appendixTargetMeasure hβ n
  let N := (n:ℝ)+1
  let w (k : Fin (n+1)) := appendixPolynomialWeight hβ k
  let θ (k : Fin (n+1)) := (shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) k
  let x (k : Fin (n+1)) := M₀.node k
  let y (k : Fin (n+1)) := M.node k
  let s (k : Fin (n+1)) := sqrt (N*w k)
  let E (k : Fin (n+1)) := (θ k-1)*(s k*p.eval (y k))^2+
    ((s k*p.eval (y k))^2-(s k*p.eval (x k))^2)
  have hN : 0<N := by dsimp only [N]; positivity
  have hZ : 0<appendixRawMass hβ n := appendix_raw_mass_pos hβ n
  have hW (k : Fin (n+1)) : 0<w k := (Finite.spectralWeights _ (betaModelFiber hβ n)).property.1 k
  have hEq : N*(appendixRawMass hβ n*M.polynomialSquareMass p-M₀.polynomialSquareMass p)=
      ∑ k : Fin (n+1), E k := by
    change N*(appendixRawMass hβ n*(∑ k, M.weight k*(p.eval (y k))^2)-
      (∑ k, M₀.weight k*(p.eval (x k))^2))=_
    rw [Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h₀ : M₀.weight k=w k := (cosine_spectral_weights_shifted hβ k).symm
    have h₁ : M.weight k=(appendixRawMass hβ n)⁻¹*(w k*θ k) := appendix_target_measure_weight hβ k
    have h₂ : (s k)^2=N*w k := sq_sqrt (mul_nonneg hN.le (hW k).le)
    rw [h₀,h₁]
    dsimp only [E]
    simp_rw [mul_pow,h₂]
    field_simp [hZ.ne']
    ring
  have hE (k : Fin (n+1)) : |E k|≤A^2*L*appendixWeightRate (appendixFarIndex k)+
      (2*A^2*D/log 2)*appendixWeightRate (appendixPairEdgeIndex k) := by
    let κ := (appendixPairEdgeIndex k:ℝ)
    let F := (appendixFarIndex k:ℝ)
    let v (z : ℝ) := s k*p.eval z
    let d (z : ℝ) := s k*p.derivative.eval z
    let I := uIcc (x k) (y k)
    have hκ : 0<κ := by dsimp only [κ]; exact_mod_cast appendixPairEdgeIndex_pos k
    have hκF : κ≤F := by dsimp only [κ,F]; exact_mod_cast min_le_right (k.val+1) (appendixFarIndex k)
    have hVal (z : ℝ) (hz : z∈I) : |v z|≤A := by
      dsimp only [v]
      rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
      exact (hSeg k z hz).1
    have hDeriv (z : ℝ) (_hz : z∈I) : HasDerivWithinAt (fun y => (v y)^2) (2*v z*d z) I z := by
      have H := ((p.hasDerivAt z).const_mul (s k)).pow 2
      change HasDerivAt (fun y => (v y)^2)
        ((↑(2:ℕ):ℝ)*(v z)^(2-1)*d z) z at H
      exact (by simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat] using H.hasDerivWithinAt)
    have hD' (z : ℝ) (hz : z∈I) : ‖2*v z*d z‖≤2*A^2*N^2/κ := by
      have hQ : |d z|≤A*N^2/κ := by
        dsimp only [d]
        rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
        exact (hSeg k z hz).2
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hVal z hz) (by norm_num)) hQ
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv hD'
      (convex_uIcc (x k) (y k)) left_mem_uIcc right_mem_uIcc
    have hS : |(v (y k))^2-(v (x k))^2|≤(2*A^2*D)/κ^2 := by
      simp only [Real.norm_eq_abs] at hV
      calc
        _ ≤ (2*A^2*N^2/κ)*|y k-x k| := hV
        _ = (2*A^2/κ)*(N^2*|y k-x k|) := by ring
        _ ≤ (2*A^2/κ)*(D/F) := mul_le_mul_of_nonneg_left (hNodes n k) (by positivity)
        _ ≤ (2*A^2/κ)*(D/κ) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hD.le hκ hκF) (by positivity)
        _ = _ := by ring
    have hS' : (2*A^2*D)/κ^2≤(2*A^2*D/log 2)*appendixWeightRate (appendixPairEdgeIndex k) := by
      change (2*A^2*D)/κ^2≤(2*A^2*D/log 2)*(log (2+κ)/κ^2)
      have h := log_le_log (by norm_num : (0:ℝ)<2) (by linarith only [hκ] : 2≤2+κ)
      have H := mul_le_mul_of_nonneg_left h (by positivity : 0≤2*A^2*D/log 2)
      have H' := div_le_div_of_nonneg_right H (sq_nonneg κ)
      exact (H'.trans_eq (by ring)).trans_eq' (by field_simp [hLog.ne'])
    have hWeight : |(θ k-1)*(v (y k))^2|≤A^2*L*appendixWeightRate (appendixFarIndex k) := by
      rw [abs_mul (θ k-1),abs_of_nonneg (sq_nonneg (v (y k)))]
      have hP := pow_le_pow_left₀ (abs_nonneg _) (hVal (y k) right_mem_uIcc) 2
      rw [sq_abs] at hP
      have hθ : |θ k-1|≤L*appendixWeightRate (appendixFarIndex k) :=
        (hGap n k).trans_eq (by dsimp only [appendixWeightRate]; ring)
      exact (mul_le_mul hθ hP (sq_nonneg _) (mul_nonneg hL.le (appendixWeightRate_nonneg _))).trans_eq (by ring)
    exact (abs_add_le _ _).trans (add_le_add hWeight (hS.trans hS'))
  have hMul (k : Fin (n+1)) : N*appendixCouplingSquareMassError hβ p k=E k := by
    have h₂ : (s k)^2=N*w k := sq_sqrt (mul_nonneg hN.le (hW k).le)
    dsimp only [appendixCouplingSquareMassError,E]
    simp_rw [mul_pow,h₂]
    change N*(w k*((θ k-1)*(p.eval (y k))^2+(p.eval (y k))^2-(p.eval (x k))^2))=_
    ring
  have hTerm (k : Fin (n+1)) : |E k|≤B*appendixWeightRate (appendixPairEdgeIndex k) := by
    have hRate := appendix_weight_rate_antitone_of_pos (appendixPairEdgeIndex_pos k)
      (min_le_right (k.val+1) (appendixFarIndex k))
    exact (hE k).trans ((add_le_add (mul_le_mul_of_nonneg_left hRate (by positivity)) le_rfl).trans_eq
      (by dsimp only [B]; ring))
  refine ⟨?_,?_,?_⟩
  · have H := hEq
    simp_rw [←hMul] at H
    rw [←Finset.mul_sum] at H
    exact (sub_eq_iff_eq_add.mp (mul_left_cancel₀ hN.ne' H)).trans (add_comm ..)
  · intro k
    have h := hTerm k
    rw [←hMul,abs_mul,abs_of_pos hN,mul_comm N] at h
    apply (le_div_iff₀ hN).mpr
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (appendixWeightRate_nonneg _))
    exact le_mul_of_one_le_right hB.le (by linarith only [hK] : 1≤1+2*K)
  · have hOut : |N*(appendixRawMass hβ n*M.polynomialSquareMass p-M₀.polynomialSquareMass p)|≤C := by
      rw [hEq]
      calc
        _ ≤ ∑ k : Fin (n+1), |E k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (n+1), B*appendixWeightRate (appendixPairEdgeIndex k) :=
          Finset.sum_le_sum fun k _ => hTerm k
        _ ≤ C := by
          rw [←Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left ((hSums n).2.trans
            (le_add_of_nonneg_left zero_le_one)) hB.le
    rw [abs_mul,abs_of_pos hN,mul_comm N] at hOut
    exact (le_div_iff₀ hN).mpr hOut

end
end PersymmetricExtremals
