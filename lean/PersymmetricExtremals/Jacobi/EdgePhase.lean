import PersymmetricExtremals.Jacobi.EdgeEquation
import PersymmetricExtremals.Oscillation.Rescale

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Oscillation
noncomputable section

private def edgeState {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    RestoringSolution (Ioo (-π) π) where
  value := edgeSolution β (n+1)
  slope := edgeSolutionSlope β (n+1)
  potential t := shiftedSize β (n+1)^2 + edgePotential β t
  value_measurable := edgeSolution_measurable β _
  slope_measurable := edgeSolutionSlope_measurable β _
  potential_measurable := by unfold edgePotential; fun_prop
  potential_continuous t ht := by
    have hc : 0 < cos (t/2) := cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
    apply continuousAt_const.add
    unfold edgePotential
    exact continuousAt_const.div (by fun_prop) (by positivity)
  first _ ht := edgeSolution_hasDerivAt β _ ht
  second _ ht := edgeSolutionSlope_hasDerivAt β _ ht
  nontrivial _ ht := edgeSolution_nontrivial hβ n ht

private def phaseDomain (r : ℝ) := (fun x : ℝ => x/r) ⁻¹' Ioo (-π) π

private theorem phaseDomain_eq {r : ℝ} (hr : 0 < r) :
    phaseDomain r = Ioo (-π*r) (π*r) := by
  ext x
  simp only [phaseDomain, mem_preimage, mem_Ioo, lt_div_iff₀ hr, div_lt_iff₀ hr]

private def scaledState {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    RestoringSolution (phaseDomain (shiftedSize β (n+1))) :=
  (edgeState hβ n).rescale _ (shiftedSize_pos hβ (Nat.succ_pos n))

/-- The continuous Prüfer angle with base angle zero for the Jacobi solution. -/
def pruferPhase {β : ℝ} (hβ : -1 < β) (n : ℕ) (t : ℝ) : ℝ :=
  (scaledState hβ n).phase 0 (shiftedSize β (n+1)*t)

@[simp] theorem pruferPhase_zero {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    pruferPhase hβ n 0 = 0 := by simp [pruferPhase, RestoringSolution.phase_self]

private theorem scaledState_cos_sin {β : ℝ} (hβ : -1 < β) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    let r := shiftedSize β (n+1)
    (scaledState hβ n).unitSin (r*t) = cos (pruferPhase hβ n t) ∧
    (scaledState hβ n).unitCos (r*t) = -sin (pruferPhase hβ n t) := by
  let r := shiftedSize β (n+1)
  let S := scaledState hβ n
  have hr : 0 < r := shiftedSize_pos hβ (Nat.succ_pos n)
  have hIo : IsOpen (phaseDomain r) := by rw [phaseDomain_eq hr]; exact isOpen_Ioo
  have hConv : Convex ℝ (phaseDomain r) := by rw [phaseDomain_eq hr]; exact convex_Ioo _ _
  have h0 : (0 : ℝ) ∈ phaseDomain r := by
    change 0/r ∈ Ioo (-π) π
    rw [zero_div]
    exact ⟨by linarith [pi_pos], pi_pos⟩
  have hx : r*t ∈ phaseDomain r := by
    change r*t/r ∈ Ioo (-π) π
    rwa [mul_comm r t, mul_div_cancel_right₀ _ hr.ne']
  have hu : 0 < S.value 0 := by
    change 0 < edgeSolution β (n+1) (0/r)
    rw [zero_div, (edgeSolution_initial β (n+1)).1]
    exact Jacobi.endpointBinomial_pos (by norm_num) _
  have hd : S.slope 0 = 0 := by
    change edgeSolutionSlope β (n+1) (0/r)/r = 0
    rw [zero_div, (edgeSolution_initial β (n+1)).2, zero_div]
  have hS : S.unitSin 0 = 1 := by
    unfold RestoringSolution.unitSin RestoringSolution.amplitude RestoringSolution.energy
    rw [hd, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, sqrt_sq hu.le, div_self hu.ne']
  have hC : S.unitCos 0 = 0 := by simp [RestoringSolution.unitCos, hd]
  have H := S.phase_representation hIo hConv h0 hx
  change S.unitSin (r*t) = cos (S.phase 0 (r*t)) ∧
    S.unitCos (r*t) = -sin (S.phase 0 (r*t))
  exact ⟨by simpa only [hS, hC, zero_mul, one_mul, add_zero] using H.2,
    by simpa only [hS, hC, zero_mul, one_mul, zero_sub] using H.1⟩

theorem pruferPhase_state {β : ℝ} (hβ : -1 < β) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    ∃ R > (0 : ℝ),
      edgeSolution β (n+1) t = R * cos (pruferPhase hβ n t) ∧
      -edgeSolutionSlope β (n+1) t / shiftedSize β (n+1) = R * sin (pruferPhase hβ n t) := by
  let r := shiftedSize β (n+1)
  let S := scaledState hβ n
  have hr : 0 < r := shiftedSize_pos hβ (Nat.succ_pos n)
  have he : r*t/r = t := by rw [mul_comm r t, mul_div_cancel_right₀ _ hr.ne']
  have hX : r*t ∈ phaseDomain r := by change r*t/r ∈ Ioo (-π) π; rwa [he]
  obtain ⟨hS,hC⟩ := scaledState_cos_sin hβ n ht
  have hR := S.amplitude_pos hX
  change edgeSolution β (n+1) (r*t/r) / S.amplitude (r*t) = _ at hS
  change (edgeSolutionSlope β (n+1) (r*t/r) / r) / S.amplitude (r*t) = _ at hC
  rw [he, div_eq_iff hR.ne'] at hS hC
  refine ⟨S.amplitude (r*t), hR, by rw [hS, mul_comm], ?_⟩
  rw [neg_div, hC]
  ring

theorem pruferPhase_hasDerivAt {β : ℝ} (hβ : -1 < β) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    HasDerivAt (pruferPhase hβ n)
      (shiftedSize β (n+1) + edgePotential β t / shiftedSize β (n+1) *
        cos (pruferPhase hβ n t)^2) t := by
  let r := shiftedSize β (n+1)
  let S := scaledState hβ n
  have hr : 0 < r := shiftedSize_pos hβ (Nat.succ_pos n)
  have he : r*t/r = t := by rw [mul_comm r t, mul_div_cancel_right₀ _ hr.ne']
  have hI : Convex ℝ (phaseDomain r) := by rw [phaseDomain_eq hr]; exact convex_Ioo _ _
  have h0 : (0 : ℝ) ∈ phaseDomain r := by
    change 0/r ∈ Ioo (-π) π
    rw [zero_div]
    exact ⟨by linarith [pi_pos], pi_pos⟩
  have hX : r*t ∈ phaseDomain r := by change r*t/r ∈ Ioo (-π) π; rwa [he]
  have h := (S.phase_hasDerivAt hI h0 hX).comp t ((hasDerivAt_id t).const_mul r)
  have hD : S.potential (r*t) = (r^2+edgePotential β t)/r^2 := by
    change (r^2+edgePotential β (r*t/r))/r^2 = _
    rw [he]
  rw [S.phaseDensity_eq hX, hD, (scaledState_cos_sin hβ n ht).1] at h
  convert h using 1
  · rfl
  · change r+edgePotential β t/r*cos (pruferPhase hβ n t)^2 =
      (1+((r^2+edgePotential β t)/r^2-1)*cos (pruferPhase hβ n t)^2)*(r*1)
    field_simp [hr.ne']
    ring

end
end PersymmetricExtremals
