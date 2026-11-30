import PersymmetricExtremals.Jacobi.AppendixWeightLogMajorants

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel
noncomputable section

variable {β : ℝ}

/-- The stronger far-index form of the logarithmic comparison (A.15). -/
theorem appendix_weight_log_sum_far_index (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let F := (appendixFarIndex i:ℝ)
      |log ((shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i)|≤
        C*log (2+F)/F^2 := by
  obtain ⟨A,hA,hPoint⟩ := appendix_node_weight_log_pointwise hβ
  obtain ⟨B,hB,hMaj⟩ := appendix_weight_log_majorants hβ
  let M := (4/3)*(1+|1/4-β^2|)
  let P := 5*B*(1+(log 2)⁻¹)
  let Q := A*M^3/log 2
  let C := P+Q
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have hM : 0<M := by dsimp [M]; positivity
  have hP : 0<P := by dsimp [P]; positivity
  have hQ : 0<Q := by dsimp [Q]; positivity
  refine ⟨C,add_pos hP hQ,?_⟩
  intro n i
  dsimp only
  let N := shiftedSize β (n+1)
  let k := (n:ℝ)+1
  let S := articleNodes β hβ (n+1)
  let S₀ := shiftedNodes hβ n
  let r := appendixFarIndex i
  let F := (r:ℝ)
  let I := Finset.univ.erase i
  let ℓ (j : Fin (n+1)) := log (|S₀.value i-S₀.value j| / |S.value i-S.value j|)
  let w (j : Fin (n+1)) := 1/((appendixFarIndex j:ℝ)*|(j.val:ℝ)-(i.val:ℝ)|)
  let v (j : Fin (n+1)) := |(j.val:ℝ)-(i.val:ℝ)|⁻¹
  have hk : 0<k := by dsimp [k]; positivity
  have hr : 0<r := appendixFarIndex_pos i
  have hF : 0<F := by
    change 0<(r:ℝ)
    exact_mod_cast hr
  have hF₁ : 1≤F := by
    change (1:ℝ)≤(r:ℝ)
    exact_mod_cast hr
  have hrk : r≤n+1 := Nat.sub_le ..
  have hFk : F≤k := by
    change (r:ℝ)≤(n:ℝ)+1
    exact_mod_cast hrk
  have hlog : log 2≤log (2+F) := log_le_log (by norm_num) (by linarith)
  have hlog₀ : 0≤log (2+F) := h₂.le.trans hlog
  have hsum : |log (S₀.gapRatio S i)| ≤ ∑ j ∈ I, |ℓ j| := by
    rw [S₀.gapRatio_log_eq_sum]
    exact Finset.abs_sum_le_sum_abs ℓ I
  by_cases hLarge : 1+|1/4-β^2|≤N
  · have hTerm (j : Fin (n+1)) (hj : j∈I) :
        |ℓ j|≤(B/F)*w j+(B/k^2)*v j :=
      hMaj n i j (Finset.mem_erase.mp hj).1.symm hLarge
    have hW : (∑ j ∈ I, w j)≤3*indexHarmonic r/F := appendix_weighted_gap_sum i
    have hV : (∑ j ∈ I, v j)≤2*indexHarmonic (n+1) := appendix_gap_sum i
    have hScale : indexHarmonic (n+1)/k^2≤ indexHarmonic r/F^2 := by
      simpa only [Nat.cast_succ] using indexHarmonic_square_scale hr hrk
    change |log (S₀.gapRatio S i)|≤C*log (2+F)/F^2
    calc
      _ ≤ ∑ j ∈ I, |ℓ j| := hsum
      _ ≤ ∑ j ∈ I, ((B/F)*w j+(B/k^2)*v j) := Finset.sum_le_sum hTerm
      _ = (B/F)*(∑ j ∈ I, w j)+(B/k^2)*(∑ j ∈ I, v j) := by
        rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
      _ ≤ (B/F)*(3*indexHarmonic r/F)+(B/k^2)*(2*indexHarmonic (n+1)) := add_le_add
        (mul_le_mul_of_nonneg_left hW (by positivity)) (mul_le_mul_of_nonneg_left hV (by positivity))
      _ = (3*B)*(indexHarmonic r/F^2)+(2*B)*(indexHarmonic (n+1)/k^2) := by
        simp only [div_eq_mul_inv,← inv_pow]
        ring
      _ ≤ (3*B)*(indexHarmonic r/F^2)+(2*B)*(indexHarmonic r/F^2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hScale (by positivity))
      _ = (5*B)*indexHarmonic r/F^2 := by ring
      _ ≤ P*log (2+F)/F^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        dsimp only [P]
        have h := mul_le_mul_of_nonneg_left (indexHarmonic_log_bound r) (show 0≤5*B by positivity)
        nlinarith only [h]
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show P≤C from le_add_of_nonneg_right hQ.le) hlog₀) (sq_nonneg _)
  have hN₀ : (3/4)*k≤N := by
    have H := shiftedSize_lower hβ (Nat.succ_pos n)
    push_cast at H
    exact H
  have hkM : k≤M := by
    dsimp only [M]
    linarith only [hN₀,lt_of_not_ge hLarge]
  have hSmall (j : Fin (n+1)) (hj : j∈I) : |ℓ j|≤A := by
    have hji : j≠i := (Finset.mem_erase.mp hj).1
    have hineq : i.val≠j.val := fun h => hji (Fin.ext h.symm)
    let d := |(j.val:ℝ)-(i.val:ℝ)|
    let m := min ((i.val:ℝ)+(j.val:ℝ)+2) (2*k-(i.val:ℝ)-(j.val:ℝ))
    let G := (appendixFarIndex j:ℝ)
    have hG : 1≤G := by
      change (1:ℝ)≤(appendixFarIndex j:ℝ)
      exact_mod_cast appendixFarIndex_pos j
    have hd : 1≤d := by
      dsimp only [d]
      rcases lt_or_gt_of_ne hineq with h|h
      · have H : (i.val:ℝ)+1≤j.val := by exact_mod_cast Nat.succ_le_of_lt h
        rw [abs_of_nonneg (by linarith only [H])]
        linarith only [H]
      · have H : (j.val:ℝ)+1≤ i.val := by exact_mod_cast Nat.succ_le_of_lt h
        rw [abs_of_nonpos (by linarith only [H])]
        linarith only [H]
    have hm : 2≤m := by
      have hi' : (i.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hj' : (j.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      change 2≤min ((i.val:ℝ)+(j.val:ℝ)+2) (2*((n:ℝ)+1)-(i.val:ℝ)-(j.val:ℝ))
      exact le_min (by linarith only [Nat.cast_nonneg (α:=ℝ) i.val,Nat.cast_nonneg (α:=ℝ) j.val])
        (by linarith only [hi',hj'])
    have hFInv : F⁻¹≤1 := inv_le_one_of_one_le₀ hF₁
    have hGInv : G⁻¹≤1 := inv_le_one_of_one_le₀ hG
    have hdm : 2≤d*m := by
      have h := mul_le_mul hd hm (by norm_num : 0≤(2:ℝ)) (zero_le_one.trans hd)
      simpa only [one_mul] using h
    calc
      _ ≤ A*(F⁻¹+G⁻¹)/(d*m) := hPoint n i j hji.symm
      _ ≤ A*(F⁻¹+G⁻¹)/2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hdm
      _ ≤ A*(1+1)/2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hFInv hGInv) hA.le) (by norm_num)
      _ = _ := by ring
  have hCount : (I.card:ℝ)≤M := by
    have hNat : I.card≤n+1 := by exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have H : (I.card:ℝ)≤k := by
      change (I.card:ℝ)≤(n:ℝ)+1
      exact_mod_cast hNat
    exact H.trans hkM
  have hBig : M*A≤Q*log (2+F)/F^2 := by
    have hF₂ : F^2≤M^2 := pow_le_pow_left₀ hF.le (hFk.trans hkM) 2
    have hL : 1≤log (2+F)/log 2 := (one_le_div h₂).mpr hlog
    calc
      _ = ((A*M^3)/M^2)*1 := by field_simp [hM.ne']
      _ ≤ ((A*M^3)/F^2)*1 := by
        rw [mul_one,mul_one]
        exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hF) hF₂
      _ ≤ ((A*M^3)/F^2)*(log (2+F)/log 2) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by dsimp only [Q]; ring
  change |log (S₀.gapRatio S i)|≤C*log (2+F)/F^2
  calc
    _ ≤ ∑ j ∈ I, |ℓ j| := hsum
    _ ≤ ∑ _ ∈ I, A := Finset.sum_le_sum hSmall
    _ = (I.card:ℝ)*A := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ M*A := mul_le_mul_of_nonneg_right hCount hA.le
    _ ≤ Q*log (2+F)/F^2 := hBig
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show Q≤C from le_add_of_nonneg_left hP.le) hlog₀) (sq_nonneg _)

private theorem weight_log_rate_le {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    log (2+b)/b^2≤(1+(log 2)⁻¹)*log (2+a)/a^2 := by
  have hb := ha.trans_le hab
  have hL : (2+b)/(2+a)≤b/a := by
    apply (div_le_div_iff₀ (show 0<2+a by positivity) ha).mpr
    nlinarith only [hab]
  have hLog : log (2+b)≤log (2+a)+b/a := by
    have h := log_le_sub_one_of_pos (show 0<(2+b)/(2+a) by positivity)
    rw [log_div (by positivity : 2+b≠0) (by positivity : 2+a≠0)] at h
    linarith only [h,hL]
  have hnonneg : 0≤log (2+a) := log_nonneg (by linarith only [ha])
  have hLog₂ := log_pos (by norm_num : (1:ℝ)<2)
  have hCost : 1≤(log 2)⁻¹*log (2+a) := by
    rw [← div_eq_inv_mul]
    exact (one_le_div hLog₂).mpr (log_le_log (by norm_num) (by linarith only [ha]))
  have hPow : a^2≤b^2 := pow_le_pow_left₀ ha.le hab 2
  have hC : (b/a)/b^2≤1/a^2 := by
    calc
      _ = (1/a)/b := by field_simp [ha.ne',hb.ne']
      _ ≤ (1/a)/a := div_le_div_of_nonneg_left (by positivity) ha hab
      _ = _ := by field_simp [ha.ne']
  calc
    _ ≤ (log (2+a)+b/a)/b^2 := div_le_div_of_nonneg_right hLog (sq_nonneg _)
    _ = log (2+a)/b^2+(b/a)/b^2 := add_div _ _ _
    _ ≤ log (2+a)/a^2+1/a^2 := add_le_add
      (div_le_div_of_nonneg_left hnonneg (sq_pos_of_pos ha) hPow) hC
    _ = (log (2+a)+1)/a^2 := (add_div _ _ _).symm
    _ ≤ _ := by apply div_le_div_of_nonneg_right _ (sq_nonneg _); nlinarith only [hCost]

/-- The exact printed endpoint-index rate for the gap products. -/
theorem appendix_weight_log_sum (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let L := (i.val:ℝ)+1
      let R := (appendixFarIndex i:ℝ)
      let κ := min L R
      |log ((shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i)|≤
        C*log (2+κ)/κ^2 := by
  obtain ⟨A,hA,hBound⟩ := appendix_weight_log_sum_far_index hβ
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨A*(1+(log 2)⁻¹),by positivity,?_⟩
  intro n i
  dsimp only
  let L := (i.val:ℝ)+1
  let R := (appendixFarIndex i:ℝ)
  let K := min L R
  have hR : 0<R := by change 0<(appendixFarIndex i:ℝ); exact_mod_cast appendixFarIndex_pos i
  have hK : 0<K := lt_min (by dsimp [L]; positivity) hR
  calc
    _ ≤ A*log (2+R)/R^2 := hBound n i
    _ = A*(log (2+R)/R^2) := by ring
    _ ≤ A*((1+(log 2)⁻¹)*log (2+K)/K^2) :=
      mul_le_mul_of_nonneg_left (weight_log_rate_le hK (min_le_right _ _)) hA.le
    _ = _ := by ring

end
end PersymmetricExtremals
