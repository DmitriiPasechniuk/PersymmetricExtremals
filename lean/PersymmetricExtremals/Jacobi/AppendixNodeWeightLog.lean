import PersymmetricExtremals.Jacobi.AppendixNodeError
import PersymmetricExtremals.Jacobi.AppendixNodeGap
import PersymmetricExtremals.Finite.CosineModelWeightData
import PersymmetricExtremals.Finite.NodeGapLogarithm

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem appendixNodeGapNumerator_pos (i j : Fin (n+1)) (hij : i≠j) :
    0 < |(j.val:ℝ)-(i.val:ℝ)| *
      min ((i.val:ℝ)+(j.val:ℝ)+2) (2*((n:ℝ)+1)-(i.val:ℝ)-(j.val:ℝ)) := by
  have hne : (j.val:ℝ)≠(i.val:ℝ) := by
    intro he
    exact hij (Fin.ext (by exact_mod_cast he.symm))
  have hi : (i.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hj : (j.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    (lt_min (by positivity) (by linarith only [hi,hj]))

theorem appendix_node_weight_log_pointwise (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i j : Fin (n+1), i≠j →
      let S := articleNodes β hβ (n+1)
      let S₀ := shiftedNodes hβ n
      let κ := (appendixFarIndex i:ℝ)
      let κ' := (appendixFarIndex j:ℝ)
      let d := |(j.val:ℝ)-(i.val:ℝ)|
      let m := min ((i.val:ℝ)+(j.val:ℝ)+2) (2*((n:ℝ)+1)-(i.val:ℝ)-(j.val:ℝ))
      |log (|S₀.value i-S₀.value j| / |S.value i-S.value j|)|≤C*(κ⁻¹+κ'⁻¹)/(d*m) := by
  obtain ⟨A,hA,hNodes⟩ := appendix_node_error hβ
  obtain ⟨B,D,hB,_,hGap⟩ := appendix_node_gap hβ
  refine ⟨A/B,div_pos hA hB,?_⟩
  intro n i j hij
  dsimp only
  let S := articleNodes β hβ (n+1)
  let S₀ := shiftedNodes hβ n
  let k := (n:ℝ)+1
  let κ := (appendixFarIndex i:ℝ)
  let κ' := (appendixFarIndex j:ℝ)
  let d := |(j.val:ℝ)-(i.val:ℝ)|
  let m := min ((i.val:ℝ)+(j.val:ℝ)+2) (2*k-(i.val:ℝ)-(j.val:ℝ))
  let U := |S₀.value i-S₀.value j|
  let V := |S.value i-S.value j|
  let E (l : Fin (n+1)) := |S.value l-S₀.value l|
  have hk : 0<k := by dsimp [k]; positivity
  have hdm : 0<d*m := appendixNodeGapNumerator_pos i j hij
  have hLow : B*(d*m/k^2)≤min U V := by
    obtain ⟨hL,_,hR,_⟩ := hGap n i j hij
    exact le_min hR hL
  have hPos : 0<B*(d*m/k^2) := mul_pos hB (div_pos hdm (sq_pos_of_pos hk))
  have hκ : 0<κ := by change 0<(appendixFarIndex i:ℝ); exact_mod_cast appendixFarIndex_pos i
  have hκ' : 0<κ' := by change 0<(appendixFarIndex j:ℝ); exact_mod_cast appendixFarIndex_pos j
  have hE (l : Fin (n+1)) :
      E l ≤ (A/(appendixFarIndex l:ℝ))/k^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hk)).mpr
    have h : k^2*E l≤A/(appendixFarIndex l:ℝ) := hNodes n l
    simpa only [mul_comm] using h
  have hEs : E i+E j≤(A*(κ⁻¹+κ'⁻¹))/k^2 := by
    calc
      _ ≤ (A/κ)/k^2+(A/κ')/k^2 := add_le_add (hE i) (hE j)
      _ = _ := by ring
  change |log (U/V)|≤(A/B)*(κ⁻¹+κ'⁻¹)/(d*m)
  calc
    _ ≤ (E i+E j)/min U V := S₀.gap_log_ratio_pointwise S hij
    _ ≤ (E i+E j)/(B*(d*m/k^2)) := div_le_div_of_nonneg_left
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) hPos hLow
    _ ≤ ((A*(κ⁻¹+κ'⁻¹))/k^2)/(B*(d*m/k^2)) :=
      div_le_div_of_nonneg_right hEs hPos.le
    _ = _ := by field_simp [hk.ne',hB.ne',hdm.ne']

end
end PersymmetricExtremals
