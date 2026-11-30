import PersymmetricExtremals.Jacobi.AppendixPruferSector
import PersymmetricExtremals.Finite.CosineAffine
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace PersymmetricExtremals

open Real Set Finite.CosineModel
open scoped ContDiff
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem appendix_shiftedNodes_value_cos (hβ : -1 < β) (i : Fin (n+1)) :
    (shiftedNodes hβ n).value i =
      (1-epsilon β n)*cos (modelAngle β i)+epsilon β n := by
  change (1-epsilon β n)*node n (1/2) (betaRight β) i+epsilon β n=_
  unfold node step modelAngle
  rw [beta_size]
  congr 3
  ring

theorem appendix_cos_taylor_bound (x y : ℝ) :
    |cos y-(cos x-sin x*(y-x))| ≤ (y-x)^2/2 := by
  by_cases he : x=y
  · subst y
    simp
  have hC : ContDiffOn ℝ 2 cos (uIcc x y) := contDiff_cos.contDiffOn
  obtain ⟨z,hz,hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) he hC
  have hD : derivWithin cos (uIcc x y) x = -sin x :=
    (hasDerivAt_cos x).hasDerivWithinAt.derivWithin ((uniqueDiffOn_uIcc he) x left_mem_uIcc)
  have hlin : taylorWithinEval cos 1 (uIcc x y) x y = cos x-sin x*(y-x) := by
    rw [show (1:ℕ)=0+1 from rfl,taylorWithinEval_succ,taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_one,hD,smul_eq_mul]
    ring
  have h₂ : iteratedDeriv 2 cos z = -cos z := by
    rw [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ',iteratedDeriv_one,
      show deriv Real.cos = fun t => -sin t from funext (fun t => (hasDerivAt_cos t).deriv)]
    exact (hasDerivAt_sin z).neg.deriv
  rw [← hlin,hT,h₂]
  norm_num only [Nat.reduceAdd,Nat.factorial_two,Nat.cast_ofNat,abs_div,abs_mul,abs_neg,
    abs_of_nonneg (sq_nonneg (y-x)),abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  simpa only [one_mul] using div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (abs_cos_le_one z) (sq_nonneg (y-x))) (show (0:ℝ)≤2 by norm_num)

private theorem sin_mul_tan_half {t : ℝ} (ht : t ∈ Ioo (0:ℝ) π) :
    sin t*tan (t/2)=1-cos t := by
  have hc : 0<cos (t/2) := cos_pos_of_mem_Ioo ⟨by linarith only [ht.1,pi_pos],by linarith only [ht.2]⟩
  rw [tan_eq_sin_div_cos,show t=2*(t/2) by ring,show 2*(t/2)/2=t/2 by ring,sin_two_mul,cos_two_mul]
  field_simp [hc.ne']
  nlinarith only [sin_sq_add_cos_sq (t/2)]

theorem appendix_epsilon_abs (β : ℝ) (n : ℕ) :
    |epsilon β n| = |1/4-β^2| /(4*shiftedSize β (n+1)^2) := by
  unfold epsilon
  rw [abs_div,abs_of_nonneg (by positivity : 0≤4*shiftedSize β (n+1)^2)]

/-- Error propagation from the drift-corrected phase to the
affine comparison nodes. The first-order angular term cancels. -/
theorem appendix_node_affine_residual (hβ : -1 < β) (i : Fin (n+1)) :
    let N := shiftedSize β (n+1)
    let t := edgeAngle hβ i
    let s := modelAngle β i
    let z := (articleNodes β hβ (n+1)).value i
    let z₀ := (shiftedNodes hβ n).value i
    |z-z₀| ≤
      sin t*(|appendixPhaseRemainder hβ n t| /N)+|t-s|^2/2+|epsilon β n| * |t-s| := by
  dsimp only
  let N := shiftedSize β (n+1)
  let t := edgeAngle hβ i
  let s := modelAngle β i
  let Q := appendixPhaseRemainder hβ n t
  let e := epsilon β n
  let W := cos t-cos s
  let T := W+sin t*(t-s)
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have ht : t ∈ Ioo (0:ℝ) π := (edgeAngle_properties hβ i).1
  have ht' : 0≤sin t := (sin_pos_of_pos_of_lt_pi ht.1 ht.2).le
  have hs : pruferPhase hβ n t=N*s := by
    rw [pruferPhase_at_node hβ n i]
    change ((i.val:ℝ)+1/2)*π = N*(((i.val:ℝ)+1/2)*π/N)
    field_simp [hN.ne']
  have hQ : Q/N=-(t-s+e*tan (t/2)) := by
    unfold Q appendixPhaseRemainder
    rw [hs]
    change (N*s-N*t-(1/4-β^2)/(4*N)*tan (t/2))/N =
      -(t-s+(1/4-β^2)/(4*N^2)*tan (t/2))
    field_simp [hN.ne']
    ring
  have hcos := sin_mul_tan_half ht
  have hTaylor : |T| ≤ |t-s|^2/2 := by
    have he : T=-(cos s-(cos t-sin t*(s-t))) := by dsimp [T,W]; ring
    rw [he,abs_neg,sq_abs]
    have h := appendix_cos_taylor_bound t s
    convert h using 1
    ring
  have hEq : (articleNodes β hβ (n+1)).value i-(shiftedNodes hβ n).value i =
      sin t*(Q/N)+T+(-e)*W := by
    rw [← (edgeAngle_properties hβ i).2,appendix_shiftedNodes_value_cos hβ i,hQ]
    change cos t-((1-e)*cos s+e) = sin t*(-(t-s+e*tan (t/2)))+T+(-e)*W
    dsimp only [T,W]
    linear_combination e*hcos
  rw [hEq]
  calc
    _ ≤ |sin t*(Q/N)+T| +|(-e)*W| := abs_add_le _ _
    _ ≤ |sin t*(Q/N)| +|T| +|(-e)*W| := add_le_add (abs_add_le _ _) le_rfl
    _ = sin t*(|Q| /N)+|T| +|e| * |W| := by
      rw [abs_mul (sin t),abs_of_nonneg ht',abs_div,abs_of_pos hN,abs_mul (-e),abs_neg]
    _ ≤ _ := add_le_add (add_le_add le_rfl hTaylor)
      (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le t s) (abs_nonneg _))

private theorem cosine_far_distance (x : ℝ) : |cos x+1| ≤ (π-x)^2/2 := by
  have h := appendix_cos_taylor_bound π x
  rw [cos_pi,sin_pi,zero_mul,sub_zero,sub_neg_eq_add,show (x-π)^2=(π-x)^2 by ring] at h
  exact h

theorem appendix_node_far_exception (hβ : -1 < β) (i : Fin (n+1))
    {D : ℝ} (_hD : 0≤D) (htD : shiftedSize β (n+1)*(π-edgeAngle hβ i) ≤ D) :
    let N := shiftedSize β (n+1)
    let E := angleErrorConstant β
    let z := (articleNodes β hβ (n+1)).value i
    let z₀ := (shiftedNodes hβ n).value i
    |z+1| ≤ (D^2/2)/N^2 ∧
    |z₀+1| ≤ ((D+E)^2/2+|1/4-β^2| /2)/N^2 := by
  dsimp only
  let N := shiftedSize β (n+1)
  let t := edgeAngle hβ i
  let s := modelAngle β i
  let E := angleErrorConstant β
  let e := epsilon β n
  let U := |1/4-β^2|
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have ht : 0<π-t := sub_pos.mpr (edgeAngle_properties hβ i).1.2
  have htD' : π-t≤D/N := (le_div_iff₀ hN).mpr (by simpa only [mul_comm] using htD)
  have hsD : |π-s|≤(D+E)/N := by
    have he : π-s=(π-t)+(t-s) := by ring
    rw [he,add_div]
    exact (abs_add_le _ _).trans (add_le_add (by rwa [abs_of_pos ht])
      (edgeAngle_global_error hβ n i))
  constructor
  · rw [← (edgeAngle_properties hβ i).2]
    calc
      _ ≤ (π-t)^2/2 := cosine_far_distance _
      _ ≤ (D/N)^2/2 := div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.le htD' 2) (by norm_num)
      _ = _ := by ring
  rw [appendix_shiftedNodes_value_cos hβ i]
  change |(1-e)*cos s+e+1| ≤ ((D+E)^2/2+U/2)/N^2
  rw [show (1-e)*cos s+e+1=(cos s+1)+e*(1-cos s) by ring]
  have hb : |1-cos s|≤2 := by
    have hu := cos_le_one s
    have hl := neg_one_le_cos s
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith only [hl]
  have hp : |cos s+1| ≤ ((D+E)/N)^2/2 := by
    refine (cosine_far_distance s).trans ?_
    rw [← sq_abs (π-s)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hsD 2) (by norm_num)
  have hε : |e|=U/(4*N^2) := appendix_epsilon_abs β n
  calc
    _ ≤ |cos s+1| +|e*(1-cos s)| := abs_add_le _ _
    _ ≤ ((D+E)/N)^2/2+(U/(4*N^2))*2 := by
      rw [abs_mul,hε]
      exact add_le_add hp (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by ring

theorem appendix_node_error_sector (hβ : -1 < β) (i : Fin (n+1))
    (hcut : appendixPhaseCutoff β ≤ shiftedSize β (n+1)*(π-edgeAngle hβ i)) :
    let N := shiftedSize β (n+1)
    let t := edgeAngle hβ i
    let z := (articleNodes β hβ (n+1)).value i
    let z₀ := (shiftedNodes hβ n).value i
    let U := |1/4-β^2|
    N^2*|z-z₀| ≤ (appendixPhaseAmplitudeSlopeConstant β/8+U^2)/(N*(π-t)) := by
  dsimp only
  let N := shiftedSize β (n+1)
  let t := edgeAngle hβ i
  let s := modelAngle β i
  let u := π-t
  let U := |1/4-β^2|
  let K := appendixPhaseAmplitudeSlopeConstant β
  let a := |t-s|
  let Q := |appendixPhaseRemainder hβ n t|
  let e := |epsilon β n|
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hN₀ : (3/4:ℝ)≤N := by
    have H := shiftedSize_lower hβ (Nat.succ_pos n)
    push_cast at H
    linarith only [H,Nat.cast_nonneg (α := ℝ) n]
  have ht : t ∈ Ioo (0:ℝ) π := (edgeAngle_properties hβ i).1
  have hu : 0<u := sub_pos.mpr ht.2
  have hU : 0≤U := abs_nonneg _
  have hcut' : 1≤N*u := by
    refine le_trans ?_ hcut
    unfold appendixPhaseCutoff
    have H : 0 ≤ appendixPotentialAbsConstant β := by unfold appendixPotentialAbsConstant; positivity
    linarith only [H]
  have hQ : Q≤K/(8*N^2*u^2) := appendixPhaseRemainder_at_node_bound hβ i hcut
  have ht₂ : sin t≤u := by
    rw [← sin_pi_sub]
    exact sin_le hu.le
  have ha : a≤U/(N^2*u) := (edgeAngle_far_remainder hβ n i).1
  have he : e=U/(4*N^2) := appendix_epsilon_abs β n
  have h₁ : N^2*(sin t*(Q/N))≤(K/8)/(N*u) := by
    calc
      _ ≤ N^2*(u*((K/(8*N^2*u^2))/N)) := mul_le_mul_of_nonneg_left
        (mul_le_mul ht₂ (div_le_div_of_nonneg_right hQ hN.le) (by positivity) hu.le) (sq_nonneg _)
      _ = _ := by field_simp [hN.ne',hu.ne']
  have h₂ : N^2*(a^2/2)≤(U^2/2)/(N*u) := by
    calc
      _ ≤ N^2*((U/(N^2*u))^2/2) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha 2) (by norm_num))
        (sq_nonneg _)
      _ = (U^2/2)/(N^2*u^2) := by field_simp [hN.ne',hu.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith only [mul_le_mul_of_nonneg_right hcut' (mul_nonneg hN.le hu.le)])
  have h₃ : N^2*(e*a) ≤ (U^2/2)/(N*u) := by
    rw [he]
    calc
      _ ≤ N^2*((U/(4*N^2))*(U/(N^2*u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity)) (sq_nonneg _)
      _ = U^2/(4*N^2*u) := by field_simp [hN.ne',hu.ne']
      _ ≤ U^2/(2*N*u) := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        have hHalf : (1/2:ℝ)≤N := (by norm_num : (1/2:ℝ)≤3/4).trans hN₀
        have H := mul_le_mul_of_nonneg_right hHalf (mul_nonneg hN.le hu.le)
        nlinarith only [H]
      _ = _ := by rw [div_div,mul_assoc]
  change N^2*|((articleNodes β hβ (n+1)).value i)-((shiftedNodes hβ n).value i)| ≤ (K/8+U^2)/(N*u)
  have h := mul_le_mul_of_nonneg_left (appendix_node_affine_residual hβ i) (sq_nonneg N)
  calc
    _ ≤ N^2*(sin t*(Q/N))+N^2*(a^2/2)+N^2*(e*a) := by
      simpa only [mul_add] using h
    _ ≤ (K/8)/(N*u)+(U^2/2)/(N*u)+(U^2/2)/(N*u) := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

end
end PersymmetricExtremals
