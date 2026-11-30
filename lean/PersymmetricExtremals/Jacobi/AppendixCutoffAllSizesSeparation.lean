import PersymmetricExtremals.Jacobi.AppendixCutoffData
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

private theorem cos_six_fifths_lt : cos (6/5:ℝ)<3/8 := by
  have H := cos_two_mul_eq_one_sub (3/5:ℝ)
  rw [show 2*(3/5:ℝ)=6/5 by norm_num] at H
  rw [H]
  have hs := sin_ge_sub_cube (by norm_num : (0:ℝ)≤3/5)
  have h := pow_le_pow_left₀
    (by norm_num : (0:ℝ)≤3/5-(3/5)^3/6) hs 2
  nlinarith only [h]

private theorem appendix_negative_shift_angle {β : ℝ} (hβ : -1<β) {n : ℕ}
    (he : epsilon β n≤0) (i : Fin (n+1)) :
    (1+(-epsilon β n)/2)*modelAngle β i≤edgeAngle hβ i := by
  let N := shiftedSize β (n+1)
  let q := -epsilon β n
  let θ := edgeAngle hβ i
  let φ := pruferPhase hβ n
  let J := Icc (0:ℝ) θ
  let d (t : ℝ) := N+edgePotential β t/N*cos (φ t)^2
  let H (t : ℝ) := φ t/2+sin (2*φ t)/4
  let G (t : ℝ) := N*t-φ t-q*H t
  let D (t : ℝ) := N-d t-q*(cos (φ t)^2*d t)
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hq : 0≤q := neg_nonneg.mpr he
  have hθ := (edgeAngle_properties hβ i).1
  have hθ₀ : 0<θ := hθ.1
  have hθπ : θ<π := hθ.2
  have hDom (t : ℝ) (ht : t∈J) : t∈Ioo (-π) π :=
    ⟨by linarith only [ht.1,pi_pos],ht.2.trans_lt hθπ⟩
  have hCos (t : ℝ) (ht : t∈J) : 0<cos (t/2) := by
    obtain ⟨h₁,h₂⟩ := hDom t ht
    exact cos_pos_of_mem_Ioo ⟨by linarith only [h₁],by linarith only [h₂]⟩
  have hV (t : ℝ) (ht : t∈J) : edgePotential β t/N= -(q*N)/cos (t/2)^2 := by
    change ((1/4-β^2)/(4*cos (t/2)^2))/N=
      -(-((1/4-β^2)/(4*N^2))*N)/cos (t/2)^2
    field_simp [hN.ne',(hCos t ht).ne']
  have hφ (t : ℝ) (ht : t∈J) : HasDerivAt φ (d t) t := pruferPhase_hasDerivAt hβ n (hDom t ht)
  have hH (t : ℝ) (ht : t∈J) : HasDerivAt H (cos (φ t)^2*d t) t := by
    have h := ((hφ t ht).div_const 2).add (((hφ t ht).const_mul 2).sin.div_const 4)
    convert h using 1
    rw [cos_two_mul]
    ring
  have hG (t : ℝ) (ht : t∈J) : HasDerivAt G (D t) t := by
    convert (((hasDerivAt_id t).const_mul N).sub (hφ t ht)).sub ((hH t ht).const_mul q) using 1
    · rfl
    · dsimp only [D]
      ring
  have hDN (t : ℝ) (ht : t∈J) : 0≤D t := by
    have hSig : d t≤N := by
      dsimp only [d]
      rw [hV t ht]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hq hN.le)) (sq_nonneg _)) (sq_nonneg _))
    have hSq : cos (t/2)^2≤1 := cos_sq_le_one _
    have hD' : d t≤N/cos (t/2)^2 :=
      hSig.trans ((le_div_iff₀ (sq_pos_of_pos (hCos t ht))).mpr (mul_le_of_le_one_right hN.le hSq))
    have hGap : N-d t=(q*cos (φ t)^2)*(N/cos (t/2)^2) := by
      dsimp only [d]
      rw [hV t ht]
      ring
    dsimp only [D]
    rw [hGap,show q*(cos (φ t)^2*d t)=(q*cos (φ t)^2)*d t by ring,← mul_sub]
    exact mul_nonneg (mul_nonneg hq (sq_nonneg _)) (sub_nonneg.mpr hD')
  have hM : MonotoneOn G J := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hG t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hG t (interior_subset ht)).deriv]; exact hDN t (interior_subset ht))
  have hG0 : G 0=0 := by simp only [G,H,φ,pruferPhase_zero,mul_zero,zero_div,sin_zero,add_zero,sub_zero]
  have hValue : N*modelAngle β i=φ θ := by
    change N*(((i.val:ℝ)+1/2)*π/N)=pruferPhase hβ n (edgeAngle hβ i)
    rw [pruferPhase_at_node hβ n i]
    field_simp [hN.ne']
  have hSin : sin (2*φ θ)=0 := by
    change sin (2*pruferPhase hβ n (edgeAngle hβ i))=0
    rw [pruferPhase_at_node hβ n i,show 2*(((i.val:ℝ)+1/2)*π)=
      (((2*i.val+1:ℕ):ℝ))*π by push_cast; ring,sin_nat_mul_pi]
  have hGθ : 0≤G θ := hG0 ▸ hM ⟨le_rfl,hθ₀.le⟩ ⟨hθ₀.le,le_rfl⟩ hθ₀.le
  dsimp only [G,H] at hGθ
  rw [hSin,zero_div,add_zero,← hValue] at hGθ
  apply le_of_mul_le_mul_left _ hN
  nlinarith only [hGθ]

/-- A model node below the cutoff cannot have its Jacobi partner on the cutoff support. -/
theorem appendix_cutoff_all_sizes_separation {β : ℝ} (hβ : -1<β) {n : ℕ}
    (i : Fin (n+1)) (hi : i∈appendixCutoffOuter hβ n) :
    (articleNodes β hβ (n+1)).value i<3/8 := by
  let N := shiftedSize β (n+1)
  let θ := edgeAngle hβ i
  let φ := modelAngle β i
  let e := epsilon β n
  let z := (articleNodes β hβ (n+1)).value i
  let z₀ := (shiftedNodes hβ n).value i
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hθ := (edgeAngle_properties hβ i).1
  have hCosθ : cos θ=z := (edgeAngle_properties hβ i).2
  have hCosφ : z₀=(1-e)*cos φ+e := appendix_shiftedNodes_value_cos hβ i
  have hφ : 0≤φ := by dsimp only [φ,modelAngle]; positivity
  have hLo : z₀<1/4 := (appendix_mem_cutoff_outer hβ).mp hi
  by_contra! h
  by_cases he : 0≤e
  · have hC : 0≤1/4-β^2 := by
      have H := mul_nonneg he (by positivity : 0≤4*N^2)
      change 0≤((1/4-β^2)/(4*N^2))*(4*N^2) at H
      rwa [div_mul_cancel₀ _ (by positivity : 4*N^2≠0)] at H
    have hBeta : -1/2≤β := by
      have H : |β|≤1/2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs]; linarith only [hC])
      linarith only [(abs_le.mp H).1]
    have hN₁ : 1≤N := by
      dsimp only [N,shiftedSize]
      push_cast
      linarith only [hBeta,Nat.cast_nonneg (α := ℝ) n]
    have he₁ : e≤1/16 := by
      apply (div_le_iff₀ (by positivity : 0<4*N^2)).mpr
      have H := mul_le_mul_of_nonneg_right hN₁ hN.le
      nlinarith only [H,hN₁,sq_nonneg β]
    have hθPi : θ≤π/2 := by
      change arccos z≤π/2
      exact arccos_le_pi_div_two.mpr ((by norm_num : (0:ℝ)≤3/8).trans h)
    have htan : tan (θ/2)≤1 := by
      rw [← tan_pi_div_four]
      apply strictMonoOn_tan.monotoneOn
      · exact ⟨by linarith only [hθ.1,pi_pos],by linarith only [hθPi,pi_pos]⟩
      · exact ⟨by linarith only [pi_pos],by linarith only [pi_pos]⟩
      · linarith only [hθPi]
    have hErr := edgeAngle_error hβ n i
    change |θ-φ|≤|1/4-β^2|/(2*N^2)*tan (θ/2) at hErr
    rw [abs_of_nonneg hC,show (1/4-β^2)/(2*N^2)=2*e by dsimp only [e,epsilon,N]; ring] at hErr
    have hErr' : |θ-φ|≤1/8 := by
      refine hErr.trans ((mul_le_of_le_one_right (by positivity) htan).trans ?_)
      linarith only [he₁]
    have hφ' : |cos θ-cos φ|≤1/8 := (abs_cos_sub_cos_le θ φ).trans hErr'
    have hCos := (abs_le.mp hφ').2
    rw [hCosθ] at hCos
    have hNonneg : 0≤e*(1-cos φ) := mul_nonneg he (sub_nonneg.mpr (cos_le_one _))
    nlinarith only [hCosφ,hNonneg,hCos,h,hLo]
  · let q := -e
    have hq : 0≤q := neg_nonneg.mpr (le_of_not_ge he)
    have hθsix : θ≤6/5 := by
      by_contra! hθ'
      have H := cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ)≤6/5) hθ.2.le hθ'
      rw [hCosθ] at H
      exact (not_lt_of_ge h) (H.trans cos_six_fifths_lt)
    have hAng : (1+q/2)*φ≤θ := appendix_negative_shift_angle hβ (le_of_not_ge he) i
    have hSq : (1+q)*φ^2≤θ^2 := by
      calc
        _ ≤ (1+q/2)^2*φ^2 := mul_le_mul_of_nonneg_right
          (by nlinarith only [sq_nonneg q]) (sq_nonneg φ)
        _ = ((1+q/2)*φ)^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by positivity) hφ) hAng 2
    have hCosLower : 1-cos φ≤φ^2/2 := by
      have H := appendix_cos_taylor_bound 0 φ
      simp only [cos_zero,sin_zero,zero_mul,sub_zero] at H
      have h : 1-cos φ≤|cos φ-1| := by
        rw [← neg_sub]
        exact neg_le_abs _
      exact h.trans H
    have H := mul_le_mul_of_nonneg_left hCosLower (by positivity : 0≤1+q)
    have hθSq := pow_le_pow_left₀ hθ.1.le hθsix 2
    have hForm : z₀=1-(1+q)*(1-cos φ) := by rw [hCosφ]; dsimp only [q]; ring
    nlinarith only [hForm,H,hSq,hθSq,hLo]

end
end PersymmetricExtremals
