import PersymmetricExtremals.Jacobi.AppendixCutoffData
import PersymmetricExtremals.Jacobi.AppendixCutoffLogTerm

namespace PersymmetricExtremals

open Real Set Filter PersymmetricExtremals.Finite.CosineModel
open scoped Topology
noncomputable section

theorem appendix_far_inverse_sum (n : ℕ) :
    (∑ i : Fin (n+1), (appendixFarIndex i:ℝ)⁻¹)≤1+log ((n:ℝ)+1) := by
  have h (i : Fin (n+1)) : appendixFarIndex i=(Fin.rev i).val+1 := by
    simp only [appendixFarIndex,Fin.val_rev]
    have H := i.isLt
    omega
  have hEq : (∑ i : Fin (n+1), (appendixFarIndex i:ℝ)⁻¹)=
      ∑ i : Fin (n+1), ((i.val+1:ℕ):ℝ)⁻¹ := by
    simp_rw [h]
    exact Equiv.sum_comp Fin.revPerm (fun i : Fin (n+1) => ((i.val+1:ℕ):ℝ)⁻¹)
  rw [hEq,Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k+1:ℕ):ℝ)⁻¹)]
  simpa only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,Nat.cast_succ] using
    harmonic_le_one_add_log (n+1)

/-- The sum of all outer node errors uses the (1+log N) bound. -/
theorem appendix_cutoff_displacement_sum {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ,
      let N := (n:ℝ)+1
      (∑ i ∈ appendixCutoffOuter hβ n, |appendixNodeDisplacement hβ i|)≤
        C*(1+log N)/N^2 := by
  obtain ⟨C,hC,hD⟩ := appendix_node_error hβ
  refine ⟨C,hC,?_⟩
  intro n
  let N := (n:ℝ)+1
  have hN : 0<N := by dsimp only [N]; positivity
  have hPoint (i : Fin (n+1)) : |appendixNodeDisplacement hβ i|≤
      (C/N^2)*(appendixFarIndex i:ℝ)⁻¹ := by
    have H : N^2*|appendixNodeDisplacement hβ i|≤C/(appendixFarIndex i:ℝ) := hD n i
    calc
      _ ≤ (C/(appendixFarIndex i:ℝ))/N^2 := (le_div_iff₀ (sq_pos_of_pos hN)).mpr (by rwa [mul_comm])
      _ = _ := by ring
  change (∑ i ∈ appendixCutoffOuter hβ n, |appendixNodeDisplacement hβ i|)≤C*(1+log N)/N^2
  calc
    _ ≤ ∑ i ∈ appendixCutoffOuter hβ n, (C/N^2)*(appendixFarIndex i:ℝ)⁻¹ :=
      Finset.sum_le_sum fun i _ => hPoint i
    _ ≤ ∑ i : Fin (n+1), (C/N^2)*(appendixFarIndex i:ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = (C/N^2)*(∑ i : Fin (n+1), (appendixFarIndex i:ℝ)⁻¹) := (Finset.mul_sum _ _ _).symm
    _ ≤ (C/N^2)*(1+log N) := mul_le_mul_of_nonneg_left (appendix_far_inverse_sum n) (by positivity)
    _ = _ := by ring

/-- The local logarithm identity gives the first and second derivatives of the outer product. -/
theorem appendix_cutoff_log_product_formulas {β : ℝ} (hβ : -1<β) (n : ℕ) (x : ℝ)
    (hSep : ∀ i∈appendixCutoffOuter hβ n, (1/8:ℝ)≤x-(shiftedNodes hβ n).value i ∧
      (1/10:ℝ)≤x-(articleNodes β hβ (n+1)).value i) :
    let F (x : ℝ) := log (appendixCutoffProduct hβ n x)
    let J := appendixCutoffOuter hβ n
    let z₀ (i : Fin (n+1)) := (shiftedNodes hβ n).value i
    let z₁ (i : Fin (n+1)) := (articleNodes β hβ (n+1)).value i
    F x=(∑ i ∈ J, appendixCutoffLogTerm (z₀ i) (z₁ i) x) ∧
      deriv F x=(∑ i ∈ J, deriv (appendixCutoffLogTerm (z₀ i) (z₁ i)) x) ∧
      deriv (deriv F) x=(∑ i ∈ J, deriv (deriv (appendixCutoffLogTerm (z₀ i) (z₁ i))) x) := by
  let F (y : ℝ) := log (appendixCutoffProduct hβ n y)
  let J := appendixCutoffOuter hβ n
  let z₀ (i : Fin (n+1)) := (shiftedNodes hβ n).value i
  let z₁ (i : Fin (n+1)) := (articleNodes β hβ (n+1)).value i
  let L (i : Fin (n+1)) := appendixCutoffLogTerm (z₀ i) (z₁ i)
  let L₁ (i : Fin (n+1)) := appendixCutoffLogFirst (z₀ i) (z₁ i)
  let L₂ (i : Fin (n+1)) := appendixCutoffLogSecond (z₀ i) (z₁ i)
  let U := Ioi (x-1/20)
  have hx : x∈U := sub_lt_self _ (by norm_num : (0:ℝ)<1/20)
  have hD (y : ℝ) (hy : y∈U) (i : Fin (n+1)) (hi : i∈J) : z₀ i<y ∧ z₁ i<y := by
    change x-1/20<y at hy
    obtain ⟨h₀,h₁⟩ := hSep i hi
    exact ⟨by dsimp only [z₀]; linarith only [h₀,hy],by dsimp only [z₁]; linarith only [h₁,hy]⟩
  have hLog (y : ℝ) (hy : y∈U) : F y=∑ i ∈ J, L i y := by
    change log (∏ i ∈ J, (y-z₀ i)/(y-z₁ i))=_
    rw [log_prod (fun i hi => div_ne_zero (sub_pos.mpr (hD y hy i hi).1).ne'
      (sub_pos.mpr (hD y hy i hi).2).ne')]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact log_div (sub_pos.mpr (hD y hy i hi).1).ne' (sub_pos.mpr (hD y hy i hi).2).ne'
  have hL (y : ℝ) (hy : y∈U) (i : Fin (n+1)) (hi : i∈J) :
      HasDerivAt (L i) (L₁ i y) y := appendix_cutoff_log_hasDerivAt (hD y hy i hi).1 (hD y hy i hi).2
  have hL₁ (y : ℝ) (hy : y∈U) (i : Fin (n+1)) (hi : i∈J) :
      HasDerivAt (L₁ i) (L₂ i y) y := appendix_cutoff_log_first_hasDerivAt (hD y hy i hi).1 (hD y hy i hi).2
  have hAt (y : ℝ) (hy : y∈U) : HasDerivAt F (∑ i ∈ J, L₁ i y) y := by
    apply (HasDerivAt.fun_sum (hL y hy)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact hLog t ht
  have hAt₁ : HasDerivAt (deriv F) (∑ i ∈ J, L₂ i x) x := by
    apply (HasDerivAt.fun_sum (hL₁ x hx)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (hAt y hy).deriv
  refine ⟨hLog x hx,(hAt x hx).deriv.trans ?_,hAt₁.deriv.trans ?_⟩
  · exact Finset.sum_congr rfl fun i hi => (hL x hx i hi).deriv.symm
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hE : deriv (L i)=ᶠ[𝓝 x] L₁ i := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact (hL y hy i hi).deriv
    exact ((hL₁ x hx i hi).congr_of_eventuallyEq hE).deriv.symm

/-- Outer factors and the summed logarithm at the scales used in A.13. -/
theorem appendix_cutoff_log_bounds {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∃ n₀ : ℕ, ∀ n≥n₀, ∀ x : ℝ, 3/8≤x →
      let N := (n:ℝ)+1
      let F (x : ℝ) := log (appendixCutoffProduct hβ n x)
      (∀ i∈appendixCutoffOuter hβ n,
        let z₀ := (shiftedNodes hβ n).value i
        let z₁ := (articleNodes β hβ (n+1)).value i
        let L := appendixCutoffLogTerm z₀ z₁
        1/10≤x-z₁ ∧ |L x|+|deriv L x|+|deriv (deriv L) x|≤C*|appendixNodeDisplacement hβ i|) ∧
      |F x|+|deriv F x|+|deriv (deriv F) x|≤C*(1+log N)/N^2 := by
  obtain ⟨n₀,hSep⟩ := appendix_cutoff_outer_separation hβ
  obtain ⟨A,hA,hD⟩ := appendix_cutoff_displacement_sum hβ
  let C := max 2110 (2110*A)
  have hC : 0<C := (by norm_num : (0:ℝ)<2110).trans_le (le_max_left _ _)
  refine ⟨C,hC,n₀,?_⟩
  intro n hn x hx
  let N := (n:ℝ)+1
  let J := appendixCutoffOuter hβ n
  let z₀ (i : Fin (n+1)) := (shiftedNodes hβ n).value i
  let z₁ (i : Fin (n+1)) := (articleNodes β hβ (n+1)).value i
  let L (i : Fin (n+1)) := appendixCutoffLogTerm (z₀ i) (z₁ i)
  let F (x : ℝ) := log (appendixCutoffProduct hβ n x)
  have hN : 0<N := by dsimp only [N]; positivity
  have hNL : 0≤1+log N := add_nonneg zero_le_one
    (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hS (i : Fin (n+1)) (hi : i∈J) : 1/10≤x-z₁ i ∧
      |L i x|+|deriv (L i) x|+|deriv (deriv (L i)) x|≤2110*|appendixNodeDisplacement hβ i| := by
    obtain ⟨h₀,h₁⟩ := hSep n hn i hi x hx
    exact ⟨h₁,appendix_cutoff_log_term_bounds ((by norm_num : (1/10:ℝ)≤1/8).trans h₀) h₁⟩
  constructor
  · intro i hi
    exact ⟨(hS i hi).1,(hS i hi).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩
  · obtain ⟨hF,hF₁,hF₂⟩ := appendix_cutoff_log_product_formulas hβ n x (fun i hi => hSep n hn i hi x hx)
    change |F x|+|deriv F x|+|deriv (deriv F) x|≤C*(1+log N)/N^2
    change F x=∑ i ∈ J, L i x at hF
    change deriv F x=∑ i ∈ J, deriv (L i) x at hF₁
    change deriv (deriv F) x=∑ i ∈ J, deriv (deriv (L i)) x at hF₂
    rw [hF,hF₁,hF₂]
    calc
      _ ≤ (∑ i ∈ J, |L i x|)+(∑ i ∈ J, |deriv (L i) x|)+
          ∑ i ∈ J, |deriv (deriv (L i)) x| :=
        add_le_add (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
          (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ i ∈ J, (|L i x|+|deriv (L i) x|+|deriv (deriv (L i)) x|) := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
      _ ≤ ∑ i ∈ J, 2110*|appendixNodeDisplacement hβ i| :=
        Finset.sum_le_sum fun i hi => (hS i hi).2
      _ = 2110*(∑ i ∈ J, |appendixNodeDisplacement hβ i|) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2110*(A*(1+log N)/N^2) := mul_le_mul_of_nonneg_left (hD n) (by norm_num)
      _ = (2110*A)*(1+log N)/N^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hNL) (sq_nonneg _)

end
end PersymmetricExtremals
