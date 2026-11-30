import PersymmetricExtremals.Jacobi.AppendixNodeError
import PersymmetricExtremals.Jacobi.AppendixPruferFineRemainder
import Mathlib.Analysis.Calculus.MeanValue

namespace PersymmetricExtremals

open Real Set Finite.CosineModel
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem appendix_model_tan_difference (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let t := edgeAngle hβ i
      let s := modelAngle β i
      |tan (t/2)-tan (s/2)| ≤ C*|t-s| / (π-t)^2 := by
  obtain ⟨c,M,hc,hM,hAngles⟩ := appendix_angle_bounds hβ
  let a := min (c/M) (1:ℝ)
  let C := π^2/(2*a^2)
  have ha : 0<a := lt_min (div_pos hc hM) zero_lt_one
  have ha₁ : a≤1 := min_le_right _ _
  have ha₂ : a≤c/M := min_le_left _ _
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n i
  dsimp only
  let t := edgeAngle hβ i
  let s := modelAngle β i
  let u := π-t
  let N := shiftedSize β (n+1)
  let κ := (appendixFarIndex i:ℝ)
  let I := uIcc t s
  let f (x : ℝ) := tan (x/2)
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have ht : t∈Ioo (0:ℝ) π := (edgeAngle_properties hβ i).1
  have hu : 0<u := sub_pos.mpr ht.2
  obtain ⟨_,_,hs₁,_,_,hu₁,hs₂,_⟩ := hAngles n i
  have hs : 0≤s := (by positivity : 0≤c*((i.val:ℝ)+1)/N).trans hs₁
  have htu : a*u≤π-t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha₁ hu.le
  have hsu : a*u≤π-s := by
    calc
      _ ≤ (c/M)*u := mul_le_mul_of_nonneg_right ha₂ hu.le
      _ ≤ (c/M)*(M*κ/N) := mul_le_mul_of_nonneg_left hu₁ (by positivity)
      _ = c*κ/N := by field_simp [hM.ne',hN.ne']
      _ ≤ _ := hs₂
  have hcos (x : ℝ) (hx : x∈I) : (a*u)/π≤cos (x/2) := by
    have hmin : 0≤x := (le_min ht.1.le hs).trans hx.1
    have hmax : x≤π-a*u := hx.2.trans (max_le (by linarith only [htu]) (by linarith only [hsu]))
    have hX : x∈Ico (0:ℝ) π := ⟨hmin,hmax.trans_lt (by linarith only [mul_pos ha hu])⟩
    have hlin := mul_le_sin (x := π/2-x/2) (by linarith only [hX.2]) (by linarith only [hX.1])
    rw [sin_pi_div_two_sub,show 2/π*(π/2-x/2)=(π-x)/π by ring] at hlin
    exact (div_le_div_of_nonneg_right (by linarith only [hmax]) pi_pos.le).trans hlin
  have hap : 0<(a*u)/π := div_pos (mul_pos ha hu) pi_pos
  have hcos' (x : ℝ) (hx : x∈I) : 0<cos (x/2) := hap.trans_le (hcos x hx)
  have hD (x : ℝ) (hx : x∈I) :
      HasDerivWithinAt f (1/(2*cos (x/2)^2)) I x := by
    have H := (hasDerivAt_tan (hcos' x hx).ne').comp x ((hasDerivAt_id x).div_const 2)
    convert H.hasDerivWithinAt using 1
    · rfl
    · ring
  have hB (x : ℝ) (hx : x∈I) : ‖1/(2*cos (x/2)^2)‖≤C/u^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/(2*cos (x/2)^2))]
    calc
      _ ≤ 1/(2*((a*u)/π)^2) := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hap.le (hcos x hx) 2) (by norm_num))
      _ = _ := by
        dsimp only [C]
        field_simp [ha.ne',hu.ne',pi_ne_zero]
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB
    (convex_uIcc t s) right_mem_uIcc left_mem_uIcc
  change |tan (t/2)-tan (s/2)| ≤ C*|t-s| /u^2
  rw [← div_mul_eq_mul_div]
  simpa only [f,Real.norm_eq_abs] using H

theorem appendix_node_angle_shift_actual (hβ : -1 < β) (i : Fin (n+1)) :
    let N := shiftedSize β (n+1)
    let t := edgeAngle hβ i
    let s := modelAngle β i
    (-(appendixPhaseRemainder hβ n t/N))=t-s+epsilon β n*tan (t/2) := by
  dsimp only
  let N := shiftedSize β (n+1)
  let t := edgeAngle hβ i
  let s := modelAngle β i
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hPhase : pruferPhase hβ n t=N*s := by
    rw [pruferPhase_at_node hβ n i]
    change ((i.val:ℝ)+1/2)*π = N*(((i.val:ℝ)+1/2)*π/N)
    field_simp [hN.ne']
  unfold appendixPhaseRemainder
  rw [hPhase]
  change -((N*s-N*t-(1/4-β^2)/(4*N)*tan (t/2))/N) =
    t-s+(1/4-β^2)/(4*N^2)*tan (t/2)
  field_simp [hN.ne']
  ring

theorem appendix_node_angle_shift (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let N := shiftedSize β (n+1)
      let t := edgeAngle hβ i
      let s := modelAngle β i
      appendixPhaseCutoff β ≤ N*(π-t) →
      |t-s+epsilon β n*tan (s/2)| ≤ C/(N^3*(π-t)^2) := by
  obtain ⟨A,hA,hTan⟩ := appendix_model_tan_difference hβ
  let K := appendixPhaseAmplitudeSlopeConstant β
  let U := |1/4-β^2|
  let C := 1+K/8+A*U^2/4
  have hK : 0≤K := by dsimp [K,appendixPhaseAmplitudeSlopeConstant,appendixPotentialSlopeAbsConstant]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n i
  dsimp only
  intro hcut
  let N := shiftedSize β (n+1)
  let t := edgeAngle hβ i
  let s := modelAngle β i
  let u := π-t
  let e := epsilon β n
  let Q := appendixPhaseRemainder hβ n t
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hu : 0<u := sub_pos.mpr (edgeAngle_properties hβ i).1.2
  have hcut' : 1≤N*u := by
    refine le_trans ?_ hcut
    unfold appendixPhaseCutoff
    have H : 0≤appendixPotentialAbsConstant β := by unfold appendixPotentialAbsConstant; positivity
    linarith only [H]
  have hExact : -(Q/N)=t-s+e*tan (t/2) := appendix_node_angle_shift_actual hβ i
  have hQ : |Q|/N≤(K/8)/(N^3*u^2) := by
    calc
      _ ≤ (K/(8*N^2*u^2))/N := div_le_div_of_nonneg_right
        (appendixPhaseRemainder_at_node_bound hβ i hcut) hN.le
      _ = _ := by field_simp [hN.ne',hu.ne']
  have hT : |tan (s/2)-tan (t/2)| ≤ A*U/(N^2*u^3) := by
    rw [abs_sub_comm]
    calc
      _ ≤ A*|t-s| /u^2 := hTan n i
      _ ≤ A*(U/(N^2*u))/u^2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (edgeAngle_far_remainder hβ n i).1 hA.le) (sq_nonneg _)
      _ = _ := by field_simp [hN.ne',hu.ne']
  have hE : |e| * |tan (s/2)-tan (t/2)|≤((A*U^2)/4)/(N^3*u^2) := by
    rw [appendix_epsilon_abs]
    change (U/(4*N^2))*_ ≤ _
    calc
      _ ≤ (U/(4*N^2))*(A*U/(N^2*u^3)) := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = ((A*U^2)/4)/(N^4*u^3) := by field_simp [hN.ne',hu.ne']
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have H := mul_le_mul_of_nonneg_right hcut' (show 0≤N^3*u^2 by positivity)
        nlinarith only [H]
  change |t-s+e*tan (s/2)|≤C/(N^3*u^2)
  rw [show t-s+e*tan (s/2)= -(Q/N)+e*(tan (s/2)-tan (t/2)) by
    rw [hExact]
    ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_div,abs_of_pos hN,abs_mul]
  calc
    _ ≤ (K/8)/(N^3*u^2)+((A*U^2)/4)/(N^3*u^2) := add_le_add hQ hE
    _ ≤ _ := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      dsimp only [C]
      linarith

theorem appendix_node_angle_shift_central (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let N := shiftedSize β (n+1)
      let t := edgeAngle hβ i
      let s := modelAngle β i
      1≤N → appendixPhaseCutoff β≤N*(π/2) → t≤π/2 →
      |t-s+epsilon β n*tan (s/2)|≤C/N^4 := by
  obtain ⟨A,hA,hTan⟩ := appendix_model_tan_difference hβ
  obtain ⟨B,hB,hRem⟩ := appendixPhaseRemainder_central_at_node_bound hβ
  let U := |1/4-β^2|
  let C := B+A*U^2/(4*π)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n i
  dsimp only
  intro hN hcut hcentral
  let N := shiftedSize β (n+1)
  let t := edgeAngle hβ i
  let s := modelAngle β i
  let ε := epsilon β n
  let Q := appendixPhaseRemainder hβ n t
  have hn : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hu : π/2≤π-t := by linarith only [hcentral]
  have hB' : |Q|/N≤B/N^4 := by
    calc
      _ ≤ (B/N^3)/N := div_le_div_of_nonneg_right (hRem n i hN hcut hcentral) hn.le
      _ = _ := by rw [div_div,show N^4=N^3*N by ring]
  have ha : |t-s|≤(U/(2*N^2))*(π/2) :=
    (edgeAngle_near_error hβ n i (hcentral.trans (by linarith only [pi_pos]))).trans
    (mul_le_mul_of_nonneg_left hcentral (by positivity))
  have hT : |tan (s/2)-tan (t/2)|≤A*U/(π*N^2) := by
    rw [abs_sub_comm]
    calc
      _ ≤ A*|t-s| /(π-t)^2 := hTan n i
      _ ≤ (A*|t-s|)/(π/2)^2 := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ (by positivity) hu 2)
      _ ≤ (A*((U/(2*N^2))*(π/2)))/(π/2)^2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha hA.le) (sq_nonneg _)
      _ = _ := by field_simp [pi_ne_zero,hn.ne']
  have hE : |ε| * |tan (s/2)-tan (t/2)|≤(A*U^2/(4*π))/N^4 := by
    rw [appendix_epsilon_abs]
    change (U/(4*N^2))*_≤_
    calc
      _ ≤ (U/(4*N^2))*(A*U/(π*N^2)) := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by field_simp [pi_ne_zero,hn.ne']
  change |t-s+ε*tan (s/2)|≤C/N^4
  have hExact : -(Q/N)=t-s+ε*tan (t/2) := appendix_node_angle_shift_actual hβ i
  rw [show t-s+ε*tan (s/2)= -(Q/N)+ε*(tan (s/2)-tan (t/2)) by
    rw [hExact]
    ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_div,abs_of_pos hn,abs_mul,show C/N^4=B/N^4+(A*U^2/(4*π))/N^4 by
    dsimp only [C]
    rw [add_div]]
  exact add_le_add hB' hE

end
end PersymmetricExtremals
