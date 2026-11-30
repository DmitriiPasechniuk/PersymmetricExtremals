import PersymmetricExtremals.Jacobi.AppendixCutoffWeightBounds

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The empty gap product makes the weight correction equal to one for a singleton. -/
theorem appendix_cutoff_weight_one {β : ℝ} (hβ : -1<β) (i : Fin 1) :
    appendixCutoffWeightFactor hβ i=1 := by
  let S₀ := shiftedNodes hβ 0
  let S := articleNodes β hβ 1
  let x := S₀.value i
  have hEmpty : Finset.univ.erase i=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact (Finset.mem_erase.mp hj).1 (Subsingleton.elim _ _)
  have hRatio : S₀.gapRatio S i=1 := by
    unfold Finite.Nodes.gapRatio
    rw [hEmpty,Finset.prod_empty]
  have hG : appendixSmoothedCutoffProduct hβ 0 x=1 := by
    by_cases hx : x≤3/8
    · exact appendix_smoothed_cutoff_constant_left hβ 0 hx
    · have hOuter : appendixCutoffOuter hβ 0=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        have hJ := (appendix_mem_cutoff_outer hβ).mp hj
        have he : j=i := Subsingleton.elim (α := Fin 1) j i
        rw [he] at hJ
        change S₀.value i<1/4 at hJ
        exact hx (hJ.le.trans (by norm_num))
      unfold appendixSmoothedCutoffProduct appendixCutoffProduct
      rw [hOuter,Finset.prod_empty,sub_self,mul_zero,add_zero]
  change S₀.gapRatio S i/appendixSmoothedCutoffProduct hβ 0 x=1
  rw [hRatio,hG,div_one]

/-- Conversion to the printed logarithmic scales above singleton size. -/
theorem appendix_cutoff_log_scale {n : ℕ} (hn : 1≤n) :
    1+log ((n:ℝ)+1)≤(1+(log 2)⁻¹)*log ((n:ℝ)+1) := by
  have ht : (2:ℝ)≤(n:ℝ)+1 := by
    have h : (1:ℝ)≤n := by exact_mod_cast hn
    linarith only [h]
  have h₂ : 0<log (2:ℝ) := log_pos (by norm_num)
  have hLog : log (2:ℝ)≤log ((n:ℝ)+1) := log_le_log (by norm_num) ht
  have h := mul_le_mul_of_nonneg_left hLog (inv_pos_of_pos h₂).le
  rw [inv_mul_cancel₀ h₂.ne'] at h
  linarith only [h]

/-- Both exact rates in Lemma A.13 for the article's correction factors. -/
theorem appendix_cutoff_weight_bounds {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let N := (n:ℝ)+1
      let κ := (appendixPairEdgeIndex i:ℝ)
      (1/2≤(shiftedNodes hβ n).value i →
        |appendixCutoffWeightFactor hβ i-1|≤C*log N/N^3) ∧
      |appendixCutoffWeightFactor hβ i-1|≤C*(log (2+κ)/κ^2+log N/N^2) := by
  obtain ⟨A,hA,hCenter⟩ := appendix_cutoff_weight_central_plus hβ
  obtain ⟨B,hB,hGlobal⟩ := appendix_cutoff_weight_global_plus hβ
  let L := 1+(log (2:ℝ))⁻¹
  let C := L*max A B
  have hL' : 0≤(log (2:ℝ))⁻¹ := (inv_pos_of_pos (log_pos (by norm_num))).le
  have hL : 1≤L := le_add_of_nonneg_right hL'
  have hM : 0<max A B := hA.trans_le (le_max_left _ _)
  have hC : 0<C := mul_pos (zero_lt_one.trans_le hL) hM
  refine ⟨C,hC,?_⟩
  intro n i
  let N := (n:ℝ)+1
  let κ := (appendixPairEdgeIndex i:ℝ)
  let R := log (2+κ)/κ^2
  have hκ : 0≤κ := by dsimp only [κ]; positivity
  have hR : 0≤R := div_nonneg (log_nonneg (by linarith only [hκ])) (sq_nonneg _)
  by_cases hn : 1≤n
  · have hLog : 1+log N≤L*log N := appendix_cutoff_log_scale hn
    have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hN : 0<N := zero_lt_one.trans_le hN₁
    have hNL : 0≤log N := log_nonneg hN₁
    refine ⟨fun hi => ?_,?_⟩
    · calc
        _ ≤ A*(1+log N)/N^3 := hCenter n i hi
        _ ≤ A*(L*log N)/N^3 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLog hA.le) (by positivity)
        _ = (L*A)*log N/N^3 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_lt_one.trans_le hL).le) hNL) (by positivity)
    · change |appendixCutoffWeightFactor hβ i-1|≤C*(R+log N/N^2)
      calc
        _ ≤ B*(R+(1+log N)/N^2) := hGlobal n i
        _ ≤ B*(L*R+(L*log N)/N^2) := mul_le_mul_of_nonneg_left
          (add_le_add (le_mul_of_one_le_left hR hL) (div_le_div_of_nonneg_right hLog (sq_nonneg _))) hB.le
        _ = (L*B)*(R+log N/N^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_lt_one.trans_le hL).le)
          (add_nonneg hR (div_nonneg hNL (sq_nonneg _)))
  · have h0 : n=0 := by omega
    subst n
    dsimp only at *
    rw [appendix_cutoff_weight_one hβ i,sub_self,abs_zero]
    norm_num only [Nat.cast_zero,zero_add,log_one,one_pow,mul_zero,zero_div,add_zero]
    exact ⟨fun _ => True.intro,mul_nonneg hC.le hR⟩

end
end PersymmetricExtremals
