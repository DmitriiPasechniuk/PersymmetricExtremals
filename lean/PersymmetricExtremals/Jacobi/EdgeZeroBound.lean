import PersymmetricExtremals.Jacobi.EdgeZeroPhase

namespace PersymmetricExtremals

open Real Set MeasureTheory
open scoped Interval
noncomputable section

theorem pruferPhase_error_integral {β : ℝ} (hβ : -1 < β) (n : ℕ) {t : ℝ} (ht : t ∈ Ico 0 π) :
    let N := shiftedSize β (n+1)
    |pruferPhase hβ n t - N*t| ≤ (1/N)*(∫ x in 0..t, |edgePotential β x|) ∧
    (1/N)*(∫ x in 0..t, |edgePotential β x|) = |1/4-β^2|/(2*N)*tan (t/2) := by
  intro r
  let C := |(1/4:ℝ)-β^2|/(2*r)
  let f x := pruferPhase hβ n x - r*x
  let g x := C*tan (x/2)
  let D x := edgePotential β x/r * cos (pruferPhase hβ n x)^2
  let B x := |edgePotential β x|/r
  have hr : 0 < r := shiftedSize_pos hβ (Nat.succ_pos n)
  have hx (x : ℝ) (hx : x ∈ Icc (0 : ℝ) t) : x ∈ Ioo (-π) π :=
    ⟨by linarith [hx.1, pi_pos], hx.2.trans_lt ht.2⟩
  have hc (x : ℝ) (h : x ∈ Icc (0 : ℝ) t) : 0 < cos (x/2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [(hx x h).1], by linarith [(hx x h).2]⟩
  have hphase : ContinuousOn (pruferPhase hβ n) (Icc 0 t) :=
    fun x h => (pruferPhase_hasDerivAt hβ n (hx x h)).continuousAt.continuousWithinAt
  have hV : ContinuousOn (edgePotential β) (Icc 0 t) := by
    unfold edgePotential
    apply continuousOn_const.div (by fun_prop)
    intro x h
    exact (mul_pos (by norm_num) (sq_pos_of_pos (hc x h))).ne'
  have hD : ContinuousOn D (Icc 0 t) :=
    (hV.div_const r).mul ((continuous_cos.continuousOn.comp hphase (mapsTo_univ _ _)).pow 2)
  have hB : ContinuousOn B (Icc 0 t) := hV.abs.div_const r
  have hf (x : ℝ) (h : x ∈ Icc (0 : ℝ) t) : HasDerivAt f (D x) x := by
    convert (pruferPhase_hasDerivAt hβ n (hx x h)).sub ((hasDerivAt_id x).const_mul r) using 1
    · rfl
    · dsimp [D]
      ring
  have hg (x : ℝ) (h : x ∈ Icc (0 : ℝ) t) : HasDerivAt g (B x) x := by
    convert ((Real.hasDerivAt_tan (hc x h).ne').comp x
      ((hasDerivAt_id x).div_const 2)).const_mul C using 1
    · rfl
    · dsimp [B, C, edgePotential]
      rw [abs_div, abs_of_pos (mul_pos (by norm_num) (sq_pos_of_pos (hc x h)))]
      field_simp [hr.ne', (hc x h).ne']
      ring
  have hf₀ : f 0 = 0 := by simp [f]
  have hg₀ : g 0 = 0 := by simp [g]
  have hDint : IntervalIntegrable D volume 0 t := hD.intervalIntegrable_of_Icc ht.1
  have hBint : IntervalIntegrable B volume 0 t := hB.intervalIntegrable_of_Icc ht.1
  -- Identify the antiderivatives using their normalized values at the endpoint.
  have hDval : (∫ x in 0..t, D x) = f t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x h => hf x (by rwa [uIcc_of_le ht.1] at h)) hDint, hf₀, sub_zero]
  have hBval : (∫ x in 0..t, B x) = g t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x h => hg x (by rwa [uIcc_of_le ht.1] at h)) hBint, hg₀, sub_zero]
  have hBform : (∫ x in 0..t, B x) = (1/r)*(∫ x in 0..t, |edgePotential β x|) := by
    simp [B, div_eq_mul_inv, mul_comm]
  refine ⟨?_, hBform.symm.trans hBval⟩
  change |f t| ≤ _
  rw [← hDval, ← hBform, ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
  apply intervalIntegral.integral_mono_on ht.1 hDint.norm hBint
  intro x _
  rw [Real.norm_eq_abs]
  dsimp [D, B]
  rw [abs_mul, abs_div, abs_of_pos hr, abs_of_nonneg (sq_nonneg (cos (pruferPhase hβ n x)))]
  apply mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hr.le)
  nlinarith [sin_sq_add_cos_sq (pruferPhase hβ n x), sq_nonneg (sin (pruferPhase hβ n x))]

theorem pruferPhase_error {β : ℝ} (hβ : -1 < β) (n : ℕ) {t : ℝ} (ht : t ∈ Ico 0 π) :
    |pruferPhase hβ n t - shiftedSize β (n+1)*t| ≤
      |1/4-β^2|/(2*shiftedSize β (n+1))*tan (t/2) :=
  (pruferPhase_error_integral hβ n ht).1.trans_eq (pruferPhase_error_integral hβ n ht).2

/-- The uniform Jacobi node estimate of Lemma 2.2. -/
theorem edgeAngle_error {β : ℝ} (hβ : -1 < β) (n : ℕ) (i : Fin (n+1)) :
    |edgeAngle hβ i - modelAngle β i| ≤
      |1/4-β^2|/(2*shiftedSize β (n+1)^2) * tan (edgeAngle hβ i/2) := by
  let r := shiftedSize β (n+1)
  let t := edgeAngle hβ i
  have hr : 0 < r := shiftedSize_pos hβ (Nat.succ_pos n)
  have ht := (edgeAngle_properties hβ i).1
  have h := pruferPhase_error hβ n (show t ∈ Ico 0 π from ⟨ht.1.le, ht.2⟩)
  have he : (pruferPhase hβ n t-r*t)/r = modelAngle β i-t := by
    rw [pruferPhase_at_node hβ n i]
    change (((i.val:ℝ)+1/2)*π-r*t)/r = ((i.val:ℝ)+1/2)*π/r-t
    rw [sub_div, mul_comm r t, mul_div_cancel_right₀ _ hr.ne']
  have h' := div_le_div_of_nonneg_right h hr.le
  have he' : |pruferPhase hβ n t-r*t|/r = |t-modelAngle β i| := by
    calc
      _ = |(pruferPhase hβ n t-r*t)/r| := by rw [abs_div, abs_of_pos hr]
      _ = _ := by rw [he, abs_sub_comm]
  rw [he'] at h'
  convert h' using 1
  change |(1/4:ℝ)-β^2|/(2*r^2)*tan (t/2) = |(1/4:ℝ)-β^2|/(2*r)*tan (t/2)/r
  field_simp [hr.ne']

theorem edgeAngle_exact_half {β : ℝ} (hβ : -1 < β)
    (h : β = -1/2 ∨ β = 1/2) (n : ℕ) (i : Fin (n+1)) :
    edgeAngle hβ i = modelAngle β i := by
  have he : (1/4:ℝ)-β^2 = 0 := by rcases h with h | h <;> rw [h] <;> norm_num
  have h := edgeAngle_error hβ n i
  rw [he, abs_zero, zero_div, zero_mul, abs_nonpos_iff] at h
  exact sub_eq_zero.mp h

end
end PersymmetricExtremals
