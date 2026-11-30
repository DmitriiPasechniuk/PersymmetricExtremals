import PersymmetricExtremals.Chains.SineContinuum.LegendreFormWeightJets
import PersymmetricExtremals.Chains.SineContinuum.LegendreGreenLogBounds

namespace PersymmetricExtremals.Chains.SineContinuum.LegendreForm

open Real Set
noncomputable section

theorem legendreLog_le_pi_div {s : ℝ} (hs : 0 < s) : legendreLog s ≤ π/s := by
  unfold legendreLog
  linarith only [log_le_sub_one_of_pos (div_pos pi_pos hs)]

theorem legendreLog_antitoneOn : AntitoneOn legendreLog (Ioi (0:ℝ)) := by
  intro a ha b hb hab
  unfold legendreLog
  apply add_le_add_right
  exact log_le_log (div_pos pi_pos hb) (div_le_div_of_nonneg_left pi_pos.le ha hab)

private theorem abs_sin_weight_second_le (f : ℝ → ℝ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) π) :
    |-sin s*f s+2*cos s*iteratedDeriv 1 f s+sin s*iteratedDeriv 2 f s| ≤
      sin s*|f s| + 2*|iteratedDeriv 1 f s| + sin s*|iteratedDeriv 2 f s| := by
  have hsin := (sin_pos_of_pos_of_lt_pi hs.1 hs.2).le
  have h' := (abs_add_le (-sin s*f s+2*cos s*iteratedDeriv 1 f s)
    (sin s*iteratedDeriv 2 f s)).trans
    (add_le_add (abs_add_le (-sin s*f s) (2*cos s*iteratedDeriv 1 f s)) le_rfl)
  simp only [abs_mul, abs_neg, abs_of_nonneg hsin, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at h'
  refine h'.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  simpa only [mul_one] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_cos_le_one s) (by norm_num)) (abs_nonneg (iteratedDeriv 1 f s))

theorem kernelLocal_weightSecond_bounds :
    ∃ C > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) (π/2),
      (∀ s ∈ Ioc 0 t,
        |iteratedDeriv 2 (fun x => sin x * leftKernelBranch t x) s| ≤ C*legendreLog t) ∧
      (∀ s ∈ Ico t π,
        |iteratedDeriv 2 (fun x => sin x * rightKernelBranch t x) s| ≤ C/s) := by
  obtain ⟨B,hB,hb⟩ := kernel_local_uniform_bounds
  let C := max (B*(1+2*π)) (B*(π+3))
  have hC : 0 < C := (mul_pos hB (by positivity)).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro t ht
  obtain ⟨hl,hr⟩ := hb t ht
  have ht' : t < π := by linarith [ht.2,pi_pos]
  have hLt : 0 ≤ legendreLog t :=
    (by norm_num : (0:ℝ) ≤ 1).trans (legendreLog_ge_one ht.1 ht'.le)
  constructor
  · intro s hs
    have hs' : s ∈ Ioo (0:ℝ) π := ⟨hs.1, hs.2.trans_lt ht'⟩
    have h := hl s ⟨hs.1.le, hs.2⟩
    let f := leftKernelBranch t
    rw [leftKernelBranch_weightSecond t hs']
    calc
      _ ≤ sin s*|f s| + 2*|iteratedDeriv 1 f s| + sin s*|iteratedDeriv 2 f s| :=
        abs_sin_weight_second_le f hs'
      _ ≤ |f s| + 2*|iteratedDeriv 1 f s| + |iteratedDeriv 2 f s| := by
        gcongr
        · exact mul_le_of_le_one_left (abs_nonneg _) (sin_le_one s)
        · exact mul_le_of_le_one_left (abs_nonneg _) (sin_le_one s)
      _ ≤ B*legendreLog t + 2*B*legendreLog t*π := by
        change |f s|+|iteratedDeriv 2 f s|+|iteratedDeriv 3 f s| ≤ _ ∧
          |iteratedDeriv 1 f s| ≤ B*legendreLog t*s at h
        have he := mul_le_mul_of_nonneg_left hs'.2.le (mul_nonneg hB.le hLt)
        linarith only [h.1,h.2,he,abs_nonneg (iteratedDeriv 3 f s)]
      _ = (B*(1+2*π))*legendreLog t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hLt
  · intro s hs
    have hs' : s ∈ Ioo (0:ℝ) π := ⟨ht.1.trans_le hs.1,hs.2⟩
    have h := hr s ⟨hs.1, hs.2.le⟩
    let f := rightKernelBranch t
    have h₁ := h.2.1 1 (by norm_num) (by norm_num)
    simp only [pow_one] at h₁
    have h₂ := h.2.1 2 (by norm_num) (by norm_num)
    have hv := h.1.trans (mul_le_mul_of_nonneg_left (legendreLog_le_pi_div hs'.1) hB.le)
    have ha : 0 ≤ sin s := (sin_pos_of_pos_of_lt_pi hs'.1 hs'.2).le
    rw [rightKernelBranch_weightSecond t hs']
    calc
      _ ≤ sin s*|f s| + 2*|iteratedDeriv 1 f s| + sin s*|iteratedDeriv 2 f s| :=
        abs_sin_weight_second_le f hs'
      _ ≤ B*(π/s) + 2*(B/s) + s*(B/s^2) := by
        have hu : sin s*|f s| ≤ B*(π/s) := by
          simpa only [one_mul] using mul_le_mul (sin_le_one s) hv (abs_nonneg _) zero_le_one
        have hw := mul_le_mul (sin_le hs'.1.le) h₂ (abs_nonneg _) hs'.1.le
        exact add_le_add (add_le_add hu
          (mul_le_mul_of_nonneg_left h₁ (by norm_num))) hw
      _ = (B*(π+3))/s := by
        field_simp [hs'.1.ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hs'.1.le

private theorem continuousOn_weightedSecond {f : ℝ → ℝ}
    (hD : ∀ s ∈ Ioo (0:ℝ) π, ∀ k ≤ (2 : ℕ),
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f s) s)
    (he : ∀ s ∈ Ioo (0:ℝ) π,
      iteratedDeriv 2 (fun x => sin x*f x) s =
        -sin s*f s+2*cos s*iteratedDeriv 1 f s+sin s*iteratedDeriv 2 f s) :
    ContinuousOn (iteratedDeriv 2 (fun x => sin x*f x)) (Ioo (0:ℝ) π) := by
  have h₀' : ContinuousOn (iteratedDeriv 0 f) (Ioo (0:ℝ) π) :=
    HasDerivAt.continuousOn (fun x hx => hD x hx 0 (by norm_num))
  have h₀ : ContinuousOn f (Ioo (0:ℝ) π) := by simpa only [iteratedDeriv_zero] using h₀'
  have h₁ := HasDerivAt.continuousOn (fun x hx => hD x hx 1 (by norm_num))
  have h₂ := HasDerivAt.continuousOn (fun x hx => hD x hx 2 (by norm_num))
  refine (((continuous_sin.neg.continuousOn.mul h₀).add
    (((continuousOn_const (c := (2:ℝ))).mul continuous_cos.continuousOn).mul h₁)).add
    (continuous_sin.continuousOn.mul h₂)).congr ?_
  exact he

theorem leftKernelBranch_weightSecond_continuousOn (t : ℝ) :
    ContinuousOn (iteratedDeriv 2 (fun x => sin x * leftKernelBranch t x)) (Ioo (0:ℝ) π) :=
  continuousOn_weightedSecond (fun _ hx => leftKernelBranch_iterated_hasDerivAt t hx)
    (fun _ hx => leftKernelBranch_weightSecond t hx)

theorem rightKernelBranch_weightSecond_continuousOn (t : ℝ) :
    ContinuousOn (iteratedDeriv 2 (fun x => sin x * rightKernelBranch t x)) (Ioo (0:ℝ) π) :=
  continuousOn_weightedSecond (fun _ hx => rightKernelBranch_iterated_hasDerivAt t hx)
    (fun _ hx => rightKernelBranch_weightSecond t hx)

end
end PersymmetricExtremals.Chains.SineContinuum.LegendreForm
