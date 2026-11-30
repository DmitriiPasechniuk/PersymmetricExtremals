import PersymmetricExtremals.Jacobi.AppendixNodeResidual

namespace PersymmetricExtremals

open Real Set Finite.CosineModel
noncomputable section

/-- The uniform bound (A.9) on the and affine comparison nodes. -/
theorem appendix_node_error {β : ℝ} (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let k := (n:ℝ)+1
      k^2*|((articleNodes β hβ (n+1)).value i)-((shiftedNodes hβ n).value i)| ≤
        C/(appendixFarIndex i:ℝ) := by
  obtain ⟨c,M,hc,hM,hAngle⟩ := appendix_angle_bounds hβ
  let D := appendixPhaseCutoff β
  let E := angleErrorConstant β
  let U := |1/4-β^2|
  let B := D^2/2+(D+E)^2/2+U/2
  let T := appendixPhaseAmplitudeSlopeConstant β/8+U^2
  let C := (16/9)*(1+T/c+B*(D/c))
  have hT : 0≤T := by
    dsimp [T,appendixPhaseAmplitudeSlopeConstant,appendixPotentialSlopeAbsConstant]
    positivity
  have hD : 0<D := by dsimp [D,appendixPhaseCutoff,appendixPotentialAbsConstant]; positivity
  have hB : 0≤B := by dsimp only [B,U]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n i
  dsimp only
  let k := (n:ℝ)+1
  let N := shiftedSize β (n+1)
  let u := π-edgeAngle hβ i
  let κ := (appendixFarIndex i:ℝ)
  let z := (articleNodes β hβ (n+1)).value i
  let z₀ := (shiftedNodes hβ n).value i
  let e := |z-z₀|
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hu : 0<u := sub_pos.mpr (edgeAngle_properties hβ i).1.2
  have hκ : 0<κ := by
    change 0<(appendixFarIndex i:ℝ)
    exact_mod_cast appendixFarIndex_pos i
  obtain ⟨_,_,_,_,hAngle₀,_,_,_⟩ := hAngle n i
  have hFar : c*κ≤N*u := by
    have h : c*κ/N≤u := hAngle₀
    exact (mul_comm u N ▸ (div_le_iff₀ hN).mp h)
  have hsize : k^2≤(16/9)*N^2 := by
    have h₁ := shiftedSize_lower hβ (Nat.succ_pos n)
    have h₁' : (3/4)*k≤N := by push_cast at h₁; exact h₁
    have hk : 0<k := by dsimp [k]; positivity
    have H := pow_le_pow_left₀ (show 0≤(3/4:ℝ)*k by positivity) h₁' 2
    nlinarith only [H]
  have hInner : N^2*e ≤ (1+T/c+B*(D/c))/κ := by
    by_cases hcut : D≤N*u
    · calc
        _ ≤ T/(N*u) := appendix_node_error_sector hβ i hcut
        _ ≤ T/(c*κ) := div_le_div_of_nonneg_left hT (mul_pos hc hκ) hFar
        _ = (T/c)/κ := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (by nlinarith only [mul_nonneg hB (div_nonneg hD.le hc.le)]) hκ.le
    · have hcut' : N*u≤D := le_of_lt (lt_of_not_ge hcut)
      have hκ' : κ≤D/c := (le_div_iff₀ hc).mpr (by
        simpa only [mul_comm κ] using hFar.trans hcut')
      obtain ⟨ht,h₀⟩ := appendix_node_far_exception hβ i hD.le hcut'
      have hf : e≤B/N^2 := by
        change |z-z₀|≤B/N^2
        rw [show z-z₀=(z+1)-(z₀+1) by ring]
        calc
          _ ≤ |z+1| +|z₀+1| := abs_sub _ _
          _ ≤ (D^2/2)/N^2+((D+E)^2/2+U/2)/N^2 := add_le_add ht h₀
          _ = _ := by dsimp only [B]; ring
      calc
        _ ≤ B := by
          calc
            _ ≤ N^2*(B/N^2) := mul_le_mul_of_nonneg_left hf (sq_nonneg _)
            _ = _ := by field_simp [hN.ne']
        _ ≤ B*(D/c)/κ := (le_div_iff₀ hκ).mpr (mul_le_mul_of_nonneg_left hκ' hB)
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hκ.le
          linarith only [div_nonneg hT hc.le]
  change k^2*e≤C/κ
  calc
    _ ≤ ((16/9)*N^2)*e := mul_le_mul_of_nonneg_right hsize (abs_nonneg _)
    _ = (16/9)*(N^2*e) := by ring
    _ ≤ (16/9)*((1+T/c+B*(D/c))/κ) := mul_le_mul_of_nonneg_left hInner (by norm_num)
    _ = _ := by dsimp only [C]; ring

end
end PersymmetricExtremals
