import PersymmetricExtremals.Jacobi.AppendixCutoffInnerLog
import PersymmetricExtremals.Jacobi.AppendixCutoffWeightGlobal

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The other sites in the comparison region, separated from the outer product. -/
def appendixCutoffInner {β : ℝ} (hβ : -1<β) {n : ℕ} (i : Fin (n+1)) : Finset (Fin (n+1)) :=
  (Finset.univ.erase i).filter fun j => 1/4≤(shiftedNodes hβ n).value j

private theorem appendix_cutoff_outer_gaps {β : ℝ} (hβ : -1<β) {n : ℕ} {i j : Fin (n+1)}
    (hi : 1/2≤(shiftedNodes hβ n).value i) (hj : j∈appendixCutoffOuter hβ n) :
    let z₀ := (shiftedNodes hβ n).value
    let z := (articleNodes β hβ (n+1)).value
    (1/8:ℝ)≤z₀ i-z₀ j ∧ (1/8:ℝ)≤z₀ i-z j ∧ 0<z i-z j := by
  let S₀ := shiftedNodes hβ n
  let S := articleNodes β hβ (n+1)
  have h₀ : S₀.value j<1/4 := (appendix_mem_cutoff_outer hβ).mp hj
  have h₁ : S.value j<3/8 := appendix_cutoff_all_sizes_separation hβ j hj
  have hji : S₀.value j<S₀.value i := by linarith only [hi,h₀]
  have hlt : i<j := S₀.strictAnti.lt_iff_gt.mp hji
  exact ⟨by linarith only [hi,h₀],by linarith only [hi,h₁],sub_pos.mpr (S.strictAnti hlt)⟩

/-- At the central sites the first product is the cutoff product. -/
theorem appendix_cutoff_factors_exact {β : ℝ} (hβ : -1<β) {n : ℕ} (i : Fin (n+1))
    (hi : 1/2≤(shiftedNodes hβ n).value i) :
    let z₀ := (shiftedNodes hβ n).value
    let z := (articleNodes β hβ (n+1)).value
    let f j := log (|z₀ i-z₀ j|/|z i-z j|)
    let g j := log ((z₀ i-z j)/(z i-z j))
    (∀ j∈appendixCutoffOuter hβ n,
      |z₀ i-z₀ j|/|z i-z j|=((z₀ i-z₀ j)/(z₀ i-z j))*((z₀ i-z j)/(z i-z j))) ∧
    log (appendixCutoffWeightFactor hβ i)=
      (∑ j ∈ appendixCutoffInner hβ i, f j)+(∑ j ∈ appendixCutoffOuter hβ n, g j) := by
  let S₀ := shiftedNodes hβ n
  let S := articleNodes β hβ (n+1)
  let z₀ := S₀.value
  let z := S.value
  let J := appendixCutoffOuter hβ n
  let f j := log (|z₀ i-z₀ j|/|z i-z j|)
  let g j := log ((z₀ i-z j)/(z i-z j))
  have hGaps (j) (hj : j∈J) := appendix_cutoff_outer_gaps hβ hi hj
  have hSplit (j) (hj : j∈J) :
      |z₀ i-z₀ j|/|z i-z j|=((z₀ i-z₀ j)/(z₀ i-z j))*((z₀ i-z j)/(z i-z j)) := by
    obtain ⟨h₀,h₁,h₂⟩ := hGaps j hj
    have ha : 0<z₀ i-z₀ j := (by norm_num : (0:ℝ)<1/8).trans_le h₀
    have hb : 0<z₀ i-z j := (by norm_num : (0:ℝ)<1/8).trans_le h₁
    rw [abs_of_pos ha,abs_of_pos h₂]
    change (z₀ i-z₀ j)/(z i-z j)=_
    have h₂' : z i-z j≠0 := h₂.ne'
    field_simp [hb.ne',h₂']
  refine ⟨hSplit,?_⟩
  have hErase : (Finset.univ.erase i).filter (fun j => ¬(1/4:ℝ)≤z₀ j)=J := by
    ext j
    rw [Finset.mem_filter,Finset.mem_erase,appendix_mem_cutoff_outer]
    simp only [Finset.mem_univ,and_true,not_le]
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    intro he
    subst j
    linarith only [hi,h]
  have hSum : (∑ j ∈ appendixCutoffInner hβ i, f j)+(∑ j ∈ J, f j)=
      ∑ j ∈ Finset.univ.erase i, f j := by
    unfold appendixCutoffInner
    rw [←hErase]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hLog := (appendix_cutoff_log_product_formulas hβ n (z₀ i) (fun j hj =>
    ⟨(hGaps j hj).1, (by norm_num : (1/10:ℝ)≤1/8).trans (hGaps j hj).2.1⟩)).1
  change log (appendixCutoffProduct hβ n (z₀ i))=
    (∑ j ∈ J, appendixCutoffLogTerm (z₀ j) (z j) (z₀ i)) at hLog
  have hθ : 0<S₀.gapRatio S i := by
    rw [S₀.gapRatio_eq]
    exact div_pos (S₀.gapProduct_pos i) (S.gapProduct_pos i)
  have hP : 0<appendixCutoffProduct hβ n (z₀ i) := by
    rw [←appendix_smoothed_cutoff_plateau hβ n hi]
    exact appendix_smoothed_cutoff_all_sizes_pos hβ n _
  change log (S₀.gapRatio S i/appendixSmoothedCutoffProduct hβ n (z₀ i))=_
  rw [appendix_smoothed_cutoff_plateau hβ n hi,log_div hθ.ne' hP.ne',
    S₀.gapRatio_log_eq_sum,←hSum,hLog,add_sub_assoc,←Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h₀,h₁,h₂⟩ := hGaps j hj
  have ha : 0<z₀ i-z₀ j := (by norm_num : (0:ℝ)<1/8).trans_le h₀
  have hb : 0<z₀ i-z j := (by norm_num : (0:ℝ)<1/8).trans_le h₁
  change f j-(log (z₀ i-z₀ j)-log (z₀ i-z j))=g j
  rw [show f j=log (z₀ i-z₀ j)-log (z i-z j) by
    unfold f; rw [abs_of_pos ha,abs_of_pos h₂,log_div ha.ne' h₂.ne'],
    show g j=log (z₀ i-z j)-log (z i-z j) by
      exact log_div hb.ne' h₂.ne']
  ring

/-- The residual outer factor depends only on the displacement of the central site. -/
theorem appendix_cutoff_outer_residual_bound {β : ℝ} (hβ : -1<β) :
    ∃ n₀ : ℕ, ∀ n≥n₀, ∀ i : Fin (n+1), 1/2≤(shiftedNodes hβ n).value i →
      ∀ j∈appendixCutoffOuter hβ n,
        let z₀ := (shiftedNodes hβ n).value
        let z := (articleNodes β hβ (n+1)).value
        |log ((z₀ i-z j)/(z i-z j))|≤10*|appendixNodeDisplacement hβ i| := by
  obtain ⟨A,hA,hFine⟩ := appendix_fine_node_error hβ
  refine ⟨⌈40*A⌉₊,?_⟩
  intro n hn i hi j hj
  let z₀ := (shiftedNodes hβ n).value
  let z := (articleNodes β hβ (n+1)).value
  let N := (n:ℝ)+1
  have hN : 0<N := by dsimp only [N]; positivity
  have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hNI : (i.val:ℝ)+1≤N := by
    dsimp only [N]
    gcongr
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hN4 : N≤N^4 := by
    have H (k : ℕ) (hk : 0<k) : N^1≤N^k :=
      pow_le_pow_right₀ hN₁ (Nat.succ_le_of_lt hk)
    simpa using H 4 (by decide)
  have hA' : 40*A≤N :=
    (Nat.le_ceil _).trans
      ((by exact_mod_cast hn : (⌈40*A⌉₊:ℝ)≤(n:ℝ)).trans (le_add_of_nonneg_right zero_le_one))
  have hFine' : |z i-z₀ i|≤A/N^4 := by
    refine (hFine n i ((by norm_num : (1/4:ℝ)≤1/2).trans hi)).trans ?_
    calc
      _ ≤ A*N/N^5 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNI hA.le) (by positivity)
      _ = _ := by field_simp [hN.ne']
  have he : |z i-z₀ i|≤1/40 :=
    hFine'.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [hA',hN4]))
  have h₁ := (appendix_cutoff_outer_gaps hβ hi hj).2.1
  have h₂ : (1/10:ℝ)≤z i-z j := by
    change (1/8:ℝ)≤z₀ i-z j at h₁
    linarith only [h₁,(abs_le.mp he).1]
  have hMin : (1/10:ℝ)≤min (z₀ i-z j) (z i-z j) :=
    le_min ((by norm_num : (1/10:ℝ)≤1/8).trans h₁) h₂
  have hg₀ : 0<z₀ i-z j := (by norm_num : (0:ℝ)<1/8).trans_le h₁
  have hg₁ : 0<z i-z j := (by norm_num : (0:ℝ)<1/10).trans_le h₂
  have HEq : |(z₀ i-z j)-(z i-z j)|=|z i-z₀ i| := by
    rw [show (z₀ i-z j)-(z i-z j)=z₀ i-z i by ring, abs_sub_comm]
  calc
    _ ≤ |(z₀ i-z j)-(z i-z j)|/min (z₀ i-z j) (z i-z j) :=
      Finite.abs_log_div_le_abs_sub_div_min hg₀ hg₁
    _ ≤ |(z₀ i-z j)-(z i-z j)|/(1/10:ℝ) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hMin
    _ = _ := by rw [HEq]; change _=10*|z i-z₀ i|; ring

end
end PersymmetricExtremals
