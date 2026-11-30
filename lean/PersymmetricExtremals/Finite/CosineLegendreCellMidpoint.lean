import PersymmetricExtremals.Finite.CosineLegendreBoundaryMass
import PersymmetricExtremals.Finite.CosineLegendreDiagonalBounds
import PersymmetricExtremals.Chains.SineContinuum.LegendreFormSmoothness
import PersymmetricExtremals.Chains.SineContinuum.MidpointQuadrature

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

private theorem kernel_weighted_trace_jump {t : ℝ} (ht : t ∈ Ioo (0:ℝ) π) :
    deriv (fun s => sin s * rightKernelBranch t s) t -
      deriv (fun s => sin s * leftKernelBranch t s) t = -1 := by
  have hL := leftKernelBranch_iterated_hasDerivAt t ht 0 (by norm_num)
  have hR := rightKernelBranch_iterated_hasDerivAt t ht 0 (by norm_num)
  simp only [iteratedDeriv_zero,zero_add] at hL hR
  have eL : deriv (fun s => sin s*leftKernelBranch t s) t =
      cos t*leftKernelBranch t t+sin t*iteratedDeriv 1 (leftKernelBranch t) t :=
    ((hasDerivAt_sin t).mul hL).deriv
  have eR : deriv (fun s => sin s*rightKernelBranch t s) t =
      cos t*rightKernelBranch t t+sin t*iteratedDeriv 1 (rightKernelBranch t) t :=
    ((hasDerivAt_sin t).mul hR).deriv
  have he : leftKernelBranch t t = rightKernelBranch t t :=
    (kernel_left le_rfl).symm.trans (kernel_right le_rfl)
  rw [eR,eL,he,iteratedDeriv_leftKernelBranch,iteratedDeriv_rightKernelBranch]
  simp only [iteratedDeriv_one,leftMode_deriv ht,rightMode_deriv ht]
  have h := (kernel_derivative_jump ht).2.2
  change sin t*((π/2)*leftFirst t*rightMode t-(π/2)*leftMode t*rightFirst t)=1 at h
  change cos t*rightKernelBranch t t+sin t*((π/2)*leftMode t*rightFirst t)-
    (cos t*rightKernelBranch t t+sin t*((π/2)*rightMode t*leftFirst t)) = -1
  linear_combination -h

/-- The cell centered at the source retains the exact derivative-jump term. -/
theorem legendreCell_midpoint_error (hβ : -1 < β) (i m : Fin (n+1))
    (hm₀ : 0 < m.val) (hmₙ : m.val < n) :
    let h := legendreStep β n
    let t := legendreNode β n i
    let z := legendreNode β n m
    |(∫ s in legendreCell β n m, sin s*kernel s t)-h*(sin z*kernel z t)| ≤
      h^3*legendreCellSecondMax β n i m/24 + h^2*(if m=i then 1 else 0)/8 := by
  dsimp only
  let a := legendreBoundary β n m.val
  let b := legendreBoundary β n (m.val+1)
  let h := legendreStep β n
  let t := legendreNode β n i
  let z := legendreNode β n m
  let M := legendreCellSecondMax β n i m
  let F (s : ℝ) := sin s*kernel s t
  let L (s : ℝ) := sin s*leftKernelBranch t s
  let R (s : ℝ) := sin s*rightKernelBranch t s
  obtain ⟨hlen,hmid⟩ := legendreCell_center_length m hm₀ hmₙ
  change b-a=h at hlen
  change (b+a)/2=z at hmid
  have hmid' : (a+b)/2=z := by linarith only [hmid]
  have hab : a ≤ b := by linarith only [hlen,legendreStep_pos hβ n]
  have hz : z ∈ Icc a b := by rw [← hmid']; exact ⟨by linarith only [hab],by linarith only [hab]⟩
  have ht := legendreNode_mem hβ i
  have hsub : Icc a b ⊆ Ioo (0:ℝ) π := fun s hs =>
    (legendreInteriorCell_bounds hβ m hm₀ hmₙ hs).1
  have hF : ContinuousOn F (Icc a b) :=
    continuous_sin.continuousOn.mul ((kernel_continuousOn_closed ht).mono
      (hsub.trans Ioo_subset_Icc_self))
  have hL (s : ℝ) (hs : s ∈ Icc a b) : ContDiffAt ℝ 2 L s := by
    apply contDiff_sin.contDiffAt.mul
    exact ((leftKernelBranch_contDiffOn_three t).contDiffAt
      (isOpen_Ioo.mem_nhds (hsub hs))).of_le (by norm_num)
  have hR (s : ℝ) (hs : s ∈ Icc a b) : ContDiffAt ℝ 2 R s := by
    apply contDiff_sin.contDiffAt.mul
    exact ((rightKernelBranch_contDiffOn_three t).contDiffAt
      (isOpen_Ioo.mem_nhds (hsub hs))).of_le (by norm_num)
  have hM := (legendreCellSecondMax_spec hβ i m hm₀ hmₙ).2
  have hML (s : ℝ) (hs : s ∈ Icc a b) (hst : s ≤ t) : |iteratedDeriv 2 L s| ≤ M :=
    hM _ (Or.inl ⟨s,⟨hs,hst⟩,rfl⟩)
  have hMR (s : ℝ) (hs : s ∈ Icc a b) (hst : t ≤ s) : |iteratedDeriv 2 R s| ≤ M :=
    hM _ (Or.inr ⟨s,⟨hs,hst⟩,rfl⟩)
  have eL {s : ℝ} (hs : s ≤ t) : F s = L s := by simp only [F,L,kernel_left hs]
  have eR {s : ℝ} (hs : t ≤ s) : F s = R s := by simp only [F,R,kernel_right hs]
  have hi₁ := (legendreBoundary_atNode hβ m i).1
  have hi₂ := (legendreBoundary_atNode hβ m i).2
  change a < t ↔ m.val ≤ i.val at hi₁
  change t < b ↔ i.val ≤ m.val at hi₂
  change |(∫ s in Icc a b, F s)-h*F z| ≤ h^3*M/24+h^2*(if m=i then 1 else 0)/8
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  rcases lt_trichotomy m.val i.val with hmi | hmi | hmi
  · have hbt : b ≤ t := le_of_not_gt fun h => hmi.not_ge (hi₂.mp h)
    have hc : (∫ s in a..b, F s)=(∫ s in a..b, L s) :=
      intervalIntegral.integral_congr (fun _ hs => eL ((by simpa only [uIcc_of_le hab] using hs :
        _ ∈ Icc a b).2.trans hbt))
    have H := Chains.SineContinuum.midpoint_rule_error hab hL (fun s hs => hML s hs (hs.2.trans hbt))
    rw [hlen,hmid'] at H
    rw [hc,eL (hz.2.trans hbt),ite_eq_right (fun e => hmi.ne (congrArg Fin.val e)),mul_zero,zero_div,add_zero]
    exact H
  · have he : m=i := Fin.ext hmi
    have hzt : z=t := congrArg (legendreNode β n) he
    have hmidₜ : (a+b)/2=t := hmid'.trans hzt
    have hat : a ≤ t := hz.1.trans_eq hzt
    have htb : t ≤ b := hzt.symm.trans_le hz.2
    have hIL : IntervalIntegrable F volume a t :=
      (hF.mono (Icc_subset_Icc_right htb)).intervalIntegrable_of_Icc hat
    have hIR : IntervalIntegrable F volume t b :=
      (hF.mono (Icc_subset_Icc_left hat)).intervalIntegrable_of_Icc htb
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hIL hIR
    have h₁ : (∫ s in a..t, F s) = (∫ s in a..t, L s) :=
      intervalIntegral.integral_congr (fun _ hs => eL
        (show _ ≤ t from (by simpa only [uIcc_of_le hat] using hs : _ ∈ Icc a t).2))
    have h₂ : (∫ s in t..b, F s) = (∫ s in t..b, R s) :=
      intervalIntegral.integral_congr (fun _ hs => eR
        (show t ≤ _ from (by simpa only [uIcc_of_le htb] using hs : _ ∈ Icc t b).1))
    rw [h₁,h₂] at hsplit
    have H := Chains.SineContinuum.midpoint_piecewise_error (a := a) (b := b) (M := M)
      (f := L) (g := R) hab
    rw [hmidₜ] at H
    have H' := H
      (fun s hs => hL s ⟨hs.1,hs.2.trans htb⟩)
      (fun s hs => hR s ⟨hat.trans hs.1,hs.2⟩)
      (fun s hs => hML s ⟨hs.1,hs.2.trans htb⟩ hs.2)
      (fun s hs => hMR s ⟨hat.trans hs.1,hs.2⟩ hs.1)
      ((eL le_rfl).symm.trans (eR le_rfl))
    dsimp only at H'
    have hjump : deriv R t-deriv L t = -1 := kernel_weighted_trace_jump ht
    rw [hlen,hjump,abs_neg,abs_one,hsplit] at H'
    rw [hzt,eL le_rfl,ite_eq_left he]
    exact H'
  · have hta : t ≤ a := le_of_not_gt fun h => hmi.not_ge (hi₁.mp h)
    have hc : (∫ s in a..b, F s)=(∫ s in a..b, R s) :=
      intervalIntegral.integral_congr (fun _ hs => eR (hta.trans
        (by simpa only [uIcc_of_le hab] using hs : _ ∈ Icc a b).1))
    have H := Chains.SineContinuum.midpoint_rule_error hab hR (fun s hs => hMR s hs (hta.trans hs.1))
    rw [hlen,hmid'] at H
    rw [hc,eR (hta.trans hz.1),ite_eq_right (fun e => hmi.ne (congrArg Fin.val e).symm),
      mul_zero,zero_div,add_zero]
    exact H

end
end PersymmetricExtremals.Finite.CosineModel
