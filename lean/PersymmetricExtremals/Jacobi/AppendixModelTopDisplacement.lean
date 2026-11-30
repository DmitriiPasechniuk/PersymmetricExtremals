import PersymmetricExtremals.Jacobi.AppendixModelGroundGrowth
import PersymmetricExtremals.Jacobi.AppendixNodeWeightFineLog

namespace PersymmetricExtremals

open Polynomial Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The fine displacement and derivative estimates used at the first node in A.12. -/
theorem appendix_model_polynomial_top_displacement {β : ℝ} (hβ : -1<β) :
    ∃ A D : ℝ, 0<A ∧ 0<D ∧ ∀ n : ℕ, ∀ m : Fin (n+1),
      (m.val:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      let i : Fin (n+1) := 0
      let z := (articleNodes β hβ (n+1)).value i
      let z₀ := (shiftedNodes hβ n).value i
      let p := shiftedModelPolynomial hβ n m
      |z-z₀|≤A/N^5 ∧
        (∀ x∈uIcc z₀ z, |p.derivative.eval x|≤D*(N^2*sqrt N)) ∧
        |p.eval z-p.eval z₀|≤A*D/(N^2*sqrt N) := by
  obtain ⟨A₀,hA₀,hNodes⟩ := appendix_fine_node_error hβ
  obtain ⟨C,hC,hBound⟩ := appendix_polynomial_segment_bounds hβ
  obtain ⟨a,_,ha,_,hWeights⟩ := appendix_cosine_and_canonical_weight_profiles hβ
  let B := (4/3:ℝ)*(1+|(1/4:ℝ)-β^2|)+4
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt B
  let E (n : ℕ) := ((n:ℝ)+1)^5*
    |(articleNodes β hβ (n+1)).value 0-(shiftedNodes hβ n).value 0|
  let A := A₀+∑ n ∈ Finset.range n₀, E n
  have hE (n : ℕ) : 0≤E n := by dsimp only [E]; positivity
  have hSum : 0≤∑ n ∈ Finset.range n₀, E n := Finset.sum_nonneg (fun n _ => hE n)
  have hA : 0<A := add_pos_of_pos_of_nonneg hA₀ hSum
  let D := C/sqrt a
  have hD : 0<D := div_pos hC (sqrt_pos.mpr ha)
  refine ⟨A,D,hA,hD,?_⟩
  intro n m hm
  let N := (n:ℝ)+1
  let i : Fin (n+1) := 0
  let z := (articleNodes β hβ (n+1)).value i
  let z₀ := (shiftedNodes hβ n).value i
  let w := appendixPolynomialWeight hβ i
  let p := shiftedModelPolynomial hβ n m
  have hi : i.val=0 := by simp [i]
  have hFar : appendixFarIndex i=n+1 := by rw [appendixFarIndex,hi,Nat.sub_zero]
  have hN : 0<N := by dsimp only [N]; positivity
  have hZ : |z-z₀|≤A/N^5 := by
    by_cases hn : n₀≤n
    · have hN' : (n₀:ℝ)≤n := by exact_mod_cast hn
      have hS := shiftedSize_lower hβ (Nat.succ_pos n)
      push_cast at hS
      have hSize : 1+|(1/4:ℝ)-β^2|≤shiftedSize β (n+1) := by
        dsimp only [B] at hn₀
        linarith only [hS,hn₀,hN']
      have hIndex : (i.val:ℝ)+1≤N/4 := by
        have H : 0≤|(1/4:ℝ)-β^2| := abs_nonneg _
        dsimp only [B] at hn₀
        rw [hi,Nat.cast_zero,zero_add]
        change (1:ℝ)≤((n:ℝ)+1)/4
        linarith only [hn₀,hN',H]
      have hNear : (1/4:ℝ)≤z₀ := appendix_shiftedNode_near_top hβ i hSize hIndex
      have H : |z-z₀|≤A₀/N^5 := by
        simpa only [hi,Nat.cast_zero,zero_add,mul_one] using hNodes n i hNear
      exact H.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hSum) (by positivity))
    · have H : E n≤A := (Finset.single_le_sum (fun k _ => hE k) (Finset.mem_range.mpr (lt_of_not_ge hn))).trans
        (le_add_of_nonneg_left hA₀.le)
      apply (le_div_iff₀ (pow_pos hN _)).mpr
      exact (mul_comm _ _).le.trans H
  have hκ : (appendixPairEdgeIndex i:ℝ)=1 := by
    rw [appendixPairEdgeIndex,hi,hFar,zero_add,min_eq_left (Nat.succ_le_succ (Nat.zero_le _)),Nat.cast_one]
  have hν : appendixNodeWeightProfile β n i=1/N^2 := by
    unfold appendixNodeWeightProfile
    rw [hi,Nat.cast_zero,zero_add,hFar,Nat.cast_succ]
    change (1/N)*(1/N)*(N/N)^(β+3/2)=1/N^2
    rw [div_self hN.ne',one_rpow,mul_one]
    field_simp [hN.ne']
  have hw : a/N^2≤w := by
    have H := (hWeights n i).1
    change a*appendixNodeWeightProfile β n i≤w at H
    rwa [hν,mul_one_div] at H
  have hNw : a/N≤N*w := by
    have H := mul_le_mul_of_nonneg_left hw hN.le
    have hEq : N*(a/N^2)=a/N := by field_simp [hN.ne']
    rwa [hEq] at H
  have hRoot : sqrt a/sqrt N≤sqrt (N*w) := by
    rw [←sqrt_div ha.le]
    exact sqrt_le_sqrt hNw
  have hSqrt : 0<sqrt N := sqrt_pos.mpr hN
  have hA' : 0<sqrt a := sqrt_pos.mpr ha
  have hDeriv (x : ℝ) (hx : x∈uIcc z₀ z) :
      |p.derivative.eval x|≤D*(N^2*sqrt N) := by
    have H := (hBound n m hm i x hx).2
    change sqrt (N*w)*|p.derivative.eval x|≤C*N^2/(appendixPairEdgeIndex i:ℝ) at H
    rw [hκ,div_one] at H
    have H' := (mul_le_mul_of_nonneg_right hRoot (abs_nonneg _)).trans H
    have H'' : |p.derivative.eval x|≤(C*N^2)/(sqrt a/sqrt N) :=
      (le_div_iff₀ (div_pos hA' hSqrt)).mpr (by simpa only [mul_comm] using H')
    refine H''.trans_eq ?_
    dsimp only [D]
    field_simp [hA'.ne',hSqrt.ne']
  refine ⟨hZ,hDeriv,?_⟩
  have hDwithin (x : ℝ) (_hx : x∈uIcc z₀ z) :
      HasDerivWithinAt p.eval (p.derivative.eval x) (uIcc z₀ z) x :=
    (p.hasDerivAt x).hasDerivWithinAt
  have hB (x : ℝ) (hx : x∈uIcc z₀ z) :
      ‖p.derivative.eval x‖≤D*(N^2*sqrt N) := by
    rw [Real.norm_eq_abs]
    exact hDeriv x hx
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDwithin hB
    (convex_uIcc z₀ z) left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs] at H
  refine H.trans ((mul_le_mul_of_nonneg_left hZ (by positivity)).trans_eq ?_)
  field_simp [hN.ne',hSqrt.ne']
  nlinarith only [sq_sqrt hN.le]

end
end PersymmetricExtremals
