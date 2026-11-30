import PersymmetricExtremals.Jacobi.AppendixNodeWeightSums

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel
noncomputable section

variable {β : ℝ}

/-- The two summable majorants for the log of one exact node-gap ratio. -/
theorem appendix_weight_log_majorants (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i j : Fin (n+1), i≠j →
      let S := articleNodes β hβ (n+1)
      let S₀ := shiftedNodes hβ n
      let k := (n:ℝ)+1
      let κ := (appendixFarIndex i:ℝ)
      let κ' := (appendixFarIndex j:ℝ)
      let d := |(j.val:ℝ)-(i.val:ℝ)|
      1+|1/4-β^2|≤shiftedSize β (n+1) →
      |log (|S₀.value i-S₀.value j| / |S.value i-S.value j|)|≤
        (C/κ)*(1/(κ'*d))+(C/k^2)*d⁻¹ := by
  obtain ⟨A,hA,hSingle⟩ := appendix_node_weight_log_pointwise hβ
  obtain ⟨B,hB,hFine⟩ := appendix_node_weight_log_near_top hβ
  let C := 1+16*A+B
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n i j hij
  dsimp only
  intro hSize
  let k := (n:ℝ)+1
  let κ := (appendixFarIndex i:ℝ)
  let κ' := (appendixFarIndex j:ℝ)
  let d := |(j.val:ℝ)-(i.val:ℝ)|
  let l := (i.val:ℝ)+(j.val:ℝ)+2
  let m := min l (κ+κ')
  let q := |log (|(shiftedNodes hβ n).value i-(shiftedNodes hβ n).value j| /
    |(articleNodes β hβ (n+1)).value i-(articleNodes β hβ (n+1)).value j|)|
  have hk : 0<k := by dsimp [k]; positivity
  have hk₁ : 1≤k := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hκ : 0<κ := by change 0<(appendixFarIndex i:ℝ); exact_mod_cast appendixFarIndex_pos i
  have hκ' : 0<κ' := by change 0<(appendixFarIndex j:ℝ); exact_mod_cast appendixFarIndex_pos j
  have hi : κ≤k := by
    dsimp only [κ]
    rw [appendixFarIndex_real]
    exact sub_le_self _ (Nat.cast_nonneg _)
  have hj : κ'≤k := by
    dsimp only [κ']
    rw [appendixFarIndex_real]
    exact sub_le_self _ (Nat.cast_nonneg _)
  have hd : 0<d := by
    apply abs_pos.mpr
    intro h
    exact hij (Fin.ext (by exact_mod_cast (sub_eq_zero.mp h).symm))
  have hl : l=2*(k+1)-(κ+κ') := by
    dsimp only [l,κ,κ']
    rw [appendixFarIndex_real i,appendixFarIndex_real j]
    dsimp only [k]
    ring
  have hC₀ : 3*A≤C := by dsimp only [C]; linarith only [hA,hB]
  have hC₁ : 16*A≤C := by dsimp only [C]; linarith only [hB]
  have hC₂ : B≤C := by dsimp only [C]; linarith only [hA]
  have hmain : q≤A*(κ⁻¹+κ'⁻¹)/(d*m) := by
    have h := hSingle n i j hij
    dsimp only at h
    change q≤A*(κ⁻¹+κ'⁻¹)/(d*min l (2*k-(i.val:ℝ)-(j.val:ℝ))) at h
    have H : 2*k-(i.val:ℝ)-(j.val:ℝ)=κ+κ' := by
      dsimp only [κ,κ']
      rw [appendixFarIndex_real i,appendixFarIndex_real j]
      dsimp only [k]
      ring
    rw [H] at h
    exact h
  by_cases hfar : κ≤k/2 ∨ κ'≤k/2
  · have hSum : κ+κ'≤(3/2)*k := by
      rcases hfar with h|h <;> linarith only [h,hi,hj]
    have hm : (κ+κ')/3≤m := by
      refine le_min ?_ ?_
      · rw [hl]
        linarith only [hSum]
      · linarith only [hκ,hκ']
    have hm₀ : 0<(κ+κ')/3 := by positivity
    change q≤(C/κ)*(1/(κ'*d))+(C/k^2)*d⁻¹
    calc
      _ ≤ A*(κ⁻¹+κ'⁻¹)/(d*m) := hmain
      _ ≤ A*(κ⁻¹+κ'⁻¹)/(d*((κ+κ')/3)) := div_le_div_of_nonneg_left
        (by positivity) (mul_pos hd hm₀) (mul_le_mul_of_nonneg_left hm hd.le)
      _ = (3*A/κ)*(1/(κ'*d)) := by
        have hsum : κ+κ'≠0 := (add_pos hκ hκ').ne'
        field_simp [hκ.ne',hκ'.ne',hd.ne',hsum]
        ring
      _ ≤ (C/κ)*(1/(κ'*d)) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hC₀ hκ.le) (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have hfar₁ : k/2≤κ := by
    by_contra h
    exact hfar (Or.inl (lt_of_not_ge h).le)
  have hfar₂ : k/2≤κ' := by
    by_contra h
    exact hfar (Or.inr (lt_of_not_ge h).le)
  by_cases htop : l≤k/4
  · have htop' : q≤B/(k^3*d) := hFine n i j hij hSize htop
    have hK : k^2*d≤k^3*d := by
      nlinarith only [mul_le_mul_of_nonneg_right hk₁ (show 0≤k^2*d by positivity)]
    change q≤(C/κ)*(1/(κ'*d))+(C/k^2)*d⁻¹
    calc
      _ ≤ B/(k^3*d) := htop'
      _ ≤ B/(k^2*d) := div_le_div_of_nonneg_left hB.le (by positivity) hK
      _ ≤ C/(k^2*d) := div_le_div_of_nonneg_right hC₂ (by positivity)
      _ = (C/k^2)*d⁻¹ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hm : k/4≤m := le_min (le_of_lt (lt_of_not_ge htop)) (by linarith only [hfar₁,hfar₂,hk])
  have hκinv : κ⁻¹≤2/k := by
    have h := one_div_le_one_div_of_le (show 0<k/2 by positivity) hfar₁
    simpa only [one_div,inv_div] using h
  have hκ'inv : κ'⁻¹≤2/k := by
    have h := one_div_le_one_div_of_le (show 0<k/2 by positivity) hfar₂
    simpa only [one_div,inv_div] using h
  change q≤(C/κ)*(1/(κ'*d))+(C/k^2)*d⁻¹
  calc
    _ ≤ A*(κ⁻¹+κ'⁻¹)/(d*m) := hmain
    _ ≤ A*(κ⁻¹+κ'⁻¹)/(d*(k/4)) := div_le_div_of_nonneg_left
      (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hm hd.le)
    _ ≤ A*(2/k+2/k)/(d*(k/4)) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hκinv hκ'inv) hA.le) (by positivity)
    _ = (16*A)/(k^2*d) := by
      field_simp [hk.ne',hd.ne']
      norm_num
    _ ≤ C/(k^2*d) := div_le_div_of_nonneg_right hC₁ (by positivity)
    _ = (C/k^2)*d⁻¹ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

end
end PersymmetricExtremals
