import PersymmetricExtremals.Jacobi.AppendixAngleSpacing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace PersymmetricExtremals

open Real Set MeasureTheory
noncomputable section

variable {β : ℝ} {n : ℕ}

/-- The angular derivative of the phase in Appendix A.4. -/
def appendixPhaseSpeed (hβ : -1 < β) (n : ℕ) (t : ℝ) : ℝ :=
  let N := shiftedSize β (n+1)
  N + edgePotential β t/N * cos (pruferPhase hβ n t)^2

/-- The derivative of the potential of the Liouville equation. -/
def appendixPotentialSlope (β t : ℝ) : ℝ :=
  (1/4-β^2)/4 * sin (t/2)/cos (t/2)^3

/-- The amplitude of the phase oscillation after division by the phase speed. -/
def appendixPhaseAmplitude (hβ : -1 < β) (n : ℕ) (t : ℝ) : ℝ :=
  edgePotential β t / appendixPhaseSpeed hβ n t

/-- Angular derivative of the phase amplitude, with the leading terms cancelled. -/
def appendixPhaseAmplitudeSlope (hβ : -1 < β) (n : ℕ) (t : ℝ) : ℝ :=
  let N := shiftedSize β (n+1)
  let P := appendixPhaseSpeed hβ n t
  appendixPotentialSlope β t*N/P^2+
    (edgePotential β t)^2*sin (2*pruferPhase hβ n t)/(N*P)

/-- The phase with its constant rate and the integrated potential drift removed. -/
def appendixPhaseRemainder (hβ : -1 < β) (n : ℕ) (t : ℝ) : ℝ :=
  let N := shiftedSize β (n+1)
  pruferPhase hβ n t-N*t-((1/4-β^2)/(4*N))*tan (t/2)

private theorem halfAngle_cos_pos {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    0<cos (t/2) :=
  cos_pos_of_mem_Ioo ⟨by linarith only [ht.1],by linarith only [ht.2]⟩

theorem appendixPotential_hasDerivAt (β : ℝ) {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    HasDerivAt (edgePotential β) (appendixPotentialSlope β t) t := by
  have h := (((hasDerivAt_cos (t/2)).comp t ((hasDerivAt_id t).div_const 2)).pow 2).const_mul 4
  have hc : 0 < 4*cos (t/2)^2 := mul_pos (by norm_num) (sq_pos_of_pos (halfAngle_cos_pos ht))
  convert (hasDerivAt_const t (1/4-β^2)).div h hc.ne' using 1
  · rfl
  · unfold appendixPotentialSlope
    have hc := (halfAngle_cos_pos ht).ne'
    dsimp
    field_simp [hc]
    ring

theorem appendixPhaseSpeed_hasDerivAt (hβ : -1 < β) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    let N := shiftedSize β (n+1)
    let P := appendixPhaseSpeed hβ n t
    let φ := pruferPhase hβ n t
    HasDerivAt (appendixPhaseSpeed hβ n)
      (appendixPotentialSlope β t/N*cos φ^2-edgePotential β t/N*P*sin (2*φ)) t := by
  dsimp only
  let N := shiftedSize β (n+1)
  let f := pruferPhase hβ n
  have hp : HasDerivAt f (appendixPhaseSpeed hβ n t) t := pruferPhase_hasDerivAt hβ n ht
  have hcos := ((hasDerivAt_cos (f t)).comp t hp).pow 2
  have hV := (appendixPotential_hasDerivAt β ht).div_const N
  convert (hV.mul hcos).const_add N using 1
  · rfl
  · rw [sin_two_mul]
    simp only [Pi.pow_apply,Function.comp_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    dsimp only [N,f]
    ring

theorem appendixPhaseAmplitude_hasDerivAt (hβ : -1 < β) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (-π) π) (hp : appendixPhaseSpeed hβ n t ≠ 0) :
    HasDerivAt (appendixPhaseAmplitude hβ n) (appendixPhaseAmplitudeSlope hβ n t) t := by
  have hN := (shiftedSize_pos hβ (Nat.succ_pos n)).ne'
  convert (appendixPotential_hasDerivAt β ht).div (appendixPhaseSpeed_hasDerivAt hβ n ht) hp using 1
  · rfl
  · let P := appendixPhaseSpeed hβ n t
    let V := edgePotential β t
    let F := appendixPotentialSlope β t
    let N := shiftedSize β (n+1)
    let φ := pruferPhase hβ n t
    change F*N/P^2+V^2*sin (2*φ)/(N*P) =
      (F*P-V*(F/N*cos φ^2-V/N*P*sin (2*φ)))/P^2
    have h : P=N+V/N*cos φ^2 := rfl
    have hP : P-V/N*cos φ^2=N := by rw [h]; ring
    rw [show F*P-V*(F/N*cos φ^2-V/N*P*sin (2*φ)) =
      F*(P-V/N*cos φ^2)+V^2/N*P*sin (2*φ) by ring, hP]
    field_simp [hN,hp]

theorem appendixPhaseRemainder_hasDerivAt (hβ : -1 < β) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    HasDerivAt (appendixPhaseRemainder hβ n)
      (edgePotential β t*cos (2*pruferPhase hβ n t)/(2*shiftedSize β (n+1))) t := by
  let N := shiftedSize β (n+1)
  let φ := pruferPhase hβ n t
  have hN := (shiftedSize_pos hβ (Nat.succ_pos n)).ne'
  have hc := (halfAngle_cos_pos ht).ne'
  have htan := (((hasDerivAt_tan hc).comp t ((hasDerivAt_id t).div_const 2))).const_mul
    ((1/4-β^2)/(4*N))
  convert ((pruferPhase_hasDerivAt hβ n ht).sub ((hasDerivAt_id t).const_mul N)).sub htan using 1
  · rfl
  · change edgePotential β t*cos (2*φ)/(2*N) =
      N+edgePotential β t/N*cos φ^2-N*1-((1/4-β^2)/(4*N))*(1/cos (t/2)^2*(1/2))
    rw [cos_two_mul]
    unfold edgePotential
    field_simp [hN,hc]
    ring

theorem appendixPhaseRemainder_integral (hβ : -1 < β) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) π) :
    appendixPhaseRemainder hβ n t =
      (1/(2*shiftedSize β (n+1)))*
        (∫ x in 0..t, edgePotential β x*cos (2*pruferPhase hβ n x)) := by
  let N := shiftedSize β (n+1)
  let φ := pruferPhase hβ n
  have hdom : Icc (0:ℝ) t ⊆ Ioo (-π) π :=
    fun _ hx => ⟨(neg_lt_zero.mpr pi_pos).trans_le hx.1,hx.2.trans_lt ht.2⟩
  have h₁ : ContinuousOn (edgePotential β) (Icc (0:ℝ) t) :=
    fun _ hx => (appendixPotential_hasDerivAt β (hdom hx)).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn φ (Icc (0:ℝ) t) :=
    fun _ hx => (pruferPhase_hasDerivAt hβ n (hdom hx)).continuousAt.continuousWithinAt
  let F (x : ℝ) := edgePotential β x*cos (2*φ x)/(2*N)
  have hF : ContinuousOn F (Icc (0:ℝ) t) :=
    (h₁.mul (continuous_cos.comp_continuousOn (continuousOn_const.mul h₂))).div_const _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => appendixPhaseRemainder_hasDerivAt hβ n
      (hdom (by simpa only [uIcc_of_le ht.1] using hx)))
    (hF.intervalIntegrable_of_Icc ht.1)
  have hzero : appendixPhaseRemainder hβ n 0 = 0 := by simp [appendixPhaseRemainder]
  rw [hzero,sub_zero] at hFTC
  rw [← hFTC,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  ring

theorem appendixPhaseAmplitudeSlope_continuousOn (hβ : -1 < β) (n : ℕ)
    {s : Set ℝ} (hs : s ⊆ Ioo (-π) π) (hP : ∀ x ∈ s, appendixPhaseSpeed hβ n x ≠ 0) :
    ContinuousOn (appendixPhaseAmplitudeSlope hβ n) s := by
  let P := appendixPhaseSpeed hβ n
  let V := edgePotential β
  let φ := pruferPhase hβ n
  have hv : ContinuousOn V s := fun _ hx =>
    (appendixPotential_hasDerivAt β (hs hx)).continuousAt.continuousWithinAt
  have hp : ContinuousOn P s := fun _ hx =>
    (appendixPhaseSpeed_hasDerivAt hβ n (hs hx)).continuousAt.continuousWithinAt
  have hf : ContinuousOn φ s := fun _ hx =>
    (pruferPhase_hasDerivAt hβ n (hs hx)).continuousAt.continuousWithinAt
  have hsin : ContinuousOn (fun x => sin (2*φ x)) s :=
    continuous_sin.comp_continuousOn (continuousOn_const.mul hf)
  have hV' : ContinuousOn (appendixPotentialSlope β) s := by
    unfold appendixPotentialSlope
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro _ hx
      exact pow_ne_zero _ (halfAngle_cos_pos (hs hx)).ne'
  exact ((hV'.mul continuousOn_const).div (hp.pow _) (fun x hx => pow_ne_zero _ (hP x hx))).add
    (((hv.pow _).mul hsin).div (continuousOn_const.mul hp)
      (fun x hx => mul_ne_zero (shiftedSize_pos hβ (Nat.succ_pos n)).ne' (hP x hx)))

theorem appendixPhaseRemainder_parts (hβ : -1 < β) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) π)
    (hP : ∀ x ∈ Icc (0:ℝ) t, appendixPhaseSpeed hβ n x ≠ 0) :
    let N := shiftedSize β (n+1)
    let φ := pruferPhase hβ n
    appendixPhaseRemainder hβ n t =
      (appendixPhaseAmplitude hβ n t*sin (2*φ t)-
        (∫ x in 0..t, appendixPhaseAmplitudeSlope hβ n x*sin (2*φ x)))/(4*N) := by
  dsimp only
  let N := shiftedSize β (n+1)
  let φ := pruferPhase hβ n
  let P := appendixPhaseSpeed hβ n
  let V := edgePotential β
  let χ := appendixPhaseAmplitude hβ n
  let D := appendixPhaseAmplitudeSlope hβ n
  let f (x : ℝ) := χ x*sin (2*φ x)
  have hdom : Icc (0:ℝ) t ⊆ Ioo (-π) π :=
    fun _ hx => ⟨(neg_lt_zero.mpr pi_pos).trans_le hx.1,hx.2.trans_lt ht.2⟩
  have hχ (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) : HasDerivAt χ (D x) x :=
    appendixPhaseAmplitude_hasDerivAt hβ n (hdom hx) (hP x hx)
  have hφ (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) : HasDerivAt φ (P x) x :=
    pruferPhase_hasDerivAt hβ n (hdom hx)
  have hf (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) :
      HasDerivAt f (D x*sin (2*φ x)+2*(V x*cos (2*φ x))) x := by
    convert (hχ x hx).mul ((hasDerivAt_sin (2*φ x)).comp x ((hφ x hx).const_mul 2)) using 1
    · rfl
    · change _ = D x*sin (2*φ x)+V x/P x*(cos (2*φ x)*(2*P x))
      have hPx : P x≠0 := hP x hx
      rw [show V x/P x*(cos (2*φ x)*(2*P x)) =
        (V x/P x*P x)*(2*cos (2*φ x)) by ring, div_mul_cancel₀ _ hPx]
      ring
  have hcs : ContinuousOn (fun x => cos (2*φ x)) (Icc (0:ℝ) t) :=
    continuous_cos.comp_continuousOn (continuousOn_const.mul (fun x hx =>
      (hφ x hx).continuousAt.continuousWithinAt))
  have hV_cont : ContinuousOn V (Icc (0:ℝ) t) := fun _ hx =>
    (appendixPotential_hasDerivAt β (hdom hx)).continuousAt.continuousWithinAt
  have hi₂ : IntervalIntegrable (fun x => V x*cos (2*φ x)) volume 0 t :=
    (hV_cont.mul hcs).intervalIntegrable_of_Icc ht.1
  have hD := appendixPhaseAmplitudeSlope_continuousOn hβ n hdom hP
  have hi₁ : IntervalIntegrable (fun x => D x*sin (2*φ x)) volume 0 t :=
    (hD.mul (continuous_sin.comp_continuousOn (continuousOn_const.mul (fun x hx =>
      (hφ x hx).continuousAt.continuousWithinAt)))).intervalIntegrable_of_Icc ht.1
  have hzero : f 0=0 := by simp [f,φ]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hf x (by simpa only [uIcc_of_le ht.1] using hx))
    (hi₁.add (hi₂.const_mul 2))
  rw [hzero,sub_zero,intervalIntegral.integral_add hi₁ (hi₂.const_mul 2),
    intervalIntegral.integral_const_mul] at hFTC
  rw [appendixPhaseRemainder_integral hβ n ht]
  change (1/(2*N))*(∫ x in 0..t, V x*cos (2*φ x)) =
    (f t-(∫ x in 0..t, D x*sin (2*φ x)))/(4*N)
  have he : f t-(∫ x in 0..t, D x*sin (2*φ x)) =
      2*(∫ x in 0..t, V x*cos (2*φ x)) := by linarith only [hFTC]
  rw [he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem appendixPhase_sin_double_at_node (hβ : -1 < β) (i : Fin (n+1)) :
    sin (2*pruferPhase hβ n (edgeAngle hβ i))=0 := by
  rw [pruferPhase_at_node hβ n i]
  have he : 2*((i.val:ℝ)+1/2)*π = ((2*i.val+1:ℕ):ℝ)*π := by push_cast; ring
  rw [← mul_assoc,he,sin_nat_mul_pi]

end
end PersymmetricExtremals
