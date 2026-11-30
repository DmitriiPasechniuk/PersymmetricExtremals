import PersymmetricExtremals.Jacobi.AppendixFineNodeError
import PersymmetricExtremals.Jacobi.AppendixNodeWeightLog

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem appendix_shiftedNode_near_top (hβ : -1 < β) (i : Fin (n+1))
    (hN : 1+|1/4-β^2| ≤ shiftedSize β (n+1))
    (hi : (i.val:ℝ)+1 ≤ ((n:ℝ)+1)/4) :
    (1/4:ℝ) ≤ (shiftedNodes hβ n).value i := by
  let N := shiftedSize β (n+1)
  let k := (n:ℝ)+1
  let U := |1/4-β^2|
  let s := modelAngle β i
  let e := epsilon β n
  have hp : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hl : (3/4)*k≤N := by
    have h := shiftedSize_lower hβ (Nat.succ_pos n)
    push_cast at h
    exact h
  have hs₀ : 0≤s := by
    change 0≤((i.val:ℝ)+1/2)*π/N
    positivity
  have hs₁ : s≤π/3 := by
    change ((i.val:ℝ)+1/2)*π/N≤π/3
    apply (div_le_iff₀ hp).mpr
    have hkn : (i.val:ℝ)+1/2≤N/3 := by linarith only [hi,hl]
    have H := mul_le_mul_of_nonneg_right hkn pi_pos.le
    nlinarith only [H]
  have hCos : (1/2:ℝ)≤cos s := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hs₀ (by linarith only [pi_pos]) hs₁
  have hN₀ : 1≤N := by linarith only [hN,abs_nonneg (1/4-β^2)]
  have hU : U≤N^2 := by
    have h := mul_le_mul_of_nonneg_right hN₀ hp.le
    change 1+U≤N at hN
    nlinarith only [h,hN]
  have he : |e|≤1/4 := by
    change |epsilon β n|≤_
    rw [appendix_epsilon_abs]
    apply (div_le_iff₀ (by positivity : 0<4*N^2)).mpr
    nlinarith only [hU]
  have he' : -(1/4:ℝ)≤e := (abs_le.mp he).1
  have hc₀ : 0≤1-cos s := sub_nonneg.mpr (cos_le_one s)
  have hc₁ : 1-cos s≤1 := by linarith only [hCos]
  have hp' : -(1/4:ℝ)≤e*(1-cos s) := by
    calc
      _ ≤ -(1/4:ℝ)*(1-cos s) := by
        nlinarith only [hc₁]
      _ ≤ _ := mul_le_mul_of_nonneg_right he' hc₀
  rw [appendix_shiftedNodes_value_cos hβ i]
  change (1/4:ℝ)≤(1-e)*cos s+e
  nlinarith only [hCos,hp']

theorem appendix_node_weight_log_near_top (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i j : Fin (n+1), i≠j →
      let k := (n:ℝ)+1
      let N := shiftedSize β (n+1)
      let S := articleNodes β hβ (n+1)
      let S₀ := shiftedNodes hβ n
      1+|1/4-β^2| ≤ N →
      (i.val:ℝ)+(j.val:ℝ)+2≤k/4 →
      |log (|S₀.value i-S₀.value j| / |S.value i-S.value j|)| ≤
        C/(k^3*|(j.val:ℝ)-(i.val:ℝ)|) := by
  obtain ⟨A,hA,hDiff⟩ := appendix_fine_node_error hβ
  obtain ⟨B,C,hB,_,hGap⟩ := appendix_node_gap hβ
  refine ⟨A/B,div_pos hA hB,?_⟩
  intro n i j hij
  dsimp only
  intro hN hsum
  let k := (n:ℝ)+1
  let l := (i.val:ℝ)+(j.val:ℝ)+2
  let S := articleNodes β hβ (n+1)
  let S₀ := shiftedNodes hβ n
  let d := |(j.val:ℝ)-(i.val:ℝ)|
  let p := |S₀.value i-S₀.value j|
  let q := |S.value i-S.value j|
  let E (s : Fin (n+1)) := |S.value s-S₀.value s|
  have hk : 0<k := by dsimp [k]; positivity
  have hl : 0<l := by dsimp [l]; positivity
  have hd : 0<d := by
    apply abs_pos.mpr
    intro h
    apply hij
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp h).symm
  have hi : (i.val:ℝ)+1≤k/4 := by
    have hj := Nat.cast_nonneg (α := ℝ) j.val
    change l≤k/4 at hsum
    dsimp only [l] at hsum
    linarith only [hsum,hj]
  have hj : (j.val:ℝ)+1≤k/4 := by
    have hi' := Nat.cast_nonneg (α := ℝ) i.val
    change l≤k/4 at hsum
    dsimp only [l] at hsum
    linarith only [hsum,hi']
  have hscale : appendixNodePairScale i j=d*l/k^2 := by
    unfold appendixNodePairScale
    change d*min l (2*k-(i.val:ℝ)-(j.val:ℝ))/k^2=_
    have h : l≤2*k-(i.val:ℝ)-(j.val:ℝ) := by
      change l≤k/4 at hsum
      dsimp only [l] at hsum ⊢
      linarith only [hsum,hk]
    rw [min_eq_left h]
  have hgap : B*(d*l/k^2)≤min p q := by
    obtain ⟨h₁,_,h₂,_⟩ := hGap n i j hij
    rw [hscale] at h₁ h₂
    exact le_min h₂ h₁
  have hpq : 0<B*(d*l/k^2) := mul_pos hB (div_pos (mul_pos hd hl) (sq_pos_of_pos hk))
  have hE : E i+E j≤A*l/k^5 := by
    calc
      _ ≤ A*((i.val:ℝ)+1)/k^5+A*((j.val:ℝ)+1)/k^5 := add_le_add
        (hDiff n i (appendix_shiftedNode_near_top hβ i hN hi))
        (hDiff n j (appendix_shiftedNode_near_top hβ j hN hj))
      _ = _ := by dsimp only [l]; ring
  change |log (p/q)| ≤ (A/B)/(k^3*d)
  calc
    _ ≤ (E i+E j)/min p q := S₀.gap_log_ratio_pointwise S hij
    _ ≤ (E i+E j)/(B*(d*l/k^2)) := div_le_div_of_nonneg_left
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) hpq hgap
    _ ≤ (A*l/k^5)/(B*(d*l/k^2)) := div_le_div_of_nonneg_right hE hpq.le
    _ = _ := by field_simp [hk.ne',hB.ne',hd.ne',hl.ne']

end
end PersymmetricExtremals
