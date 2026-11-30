import PersymmetricExtremals.Chains.SineContinuum.LegendreFormBranchBounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace PersymmetricExtremals.Chains.SineContinuum.LegendreForm

open Real Set
noncomputable section

def legendreLog (s : ℝ) : ℝ := 1 + log (π / s)

private theorem halfAngleCos_lower {s : ℝ} (hs : s ∈ Ico (0:ℝ) π) :
    (π-s)/π ≤ cos (s/2) := by
  have h := mul_le_sin (x := π/2-s/2) (by linarith [hs.2]) (by linarith [hs.1])
  rwa [sin_pi_div_two_sub, show 2/π*(π/2-s/2) = (π-s)/π by ring] at h

theorem leftMode_log_upper {s : ℝ} (hs : s ∈ Ico (0:ℝ) π) :
    1 ≤ leftMode s ∧ leftMode s ≤ legendreLog (π-s) := by
  let p := angularParameter s
  obtain ⟨h₁,h₂⟩ := parameter_value_bounds (angularParameter_mem hs)
  change 1-(1/4)*log (1-p) ≤ leftMode s at h₁
  change leftMode s ≤ 1-(1/π)*log (1-p) at h₂
  have hp := angularParameter_mem hs
  have hl := log_nonpos (sub_nonneg.mpr hp.2.le) (by linarith [hp.1])
  refine ⟨by linarith only [h₁,hl], ?_⟩
  have hq : 0 < (π-s)/π := div_pos (sub_pos.mpr hs.2) pi_pos
  have hcos := halfAngleCos_lower hs
  have hcos' : 0 < cos (s/2) := hq.trans_le hcos
  have hc := log_le_log hq hcos
  have hL : 0 ≤ log (π/(π-s)) :=
    log_nonneg ((one_le_div (sub_pos.mpr hs.2)).mpr (by linarith [hs.1]))
  rw [show p = angularParameter s by rfl, one_sub_angularParameter, log_pow] at h₂
  have he : log ((π-s)/π) = -log (π/(π-s)) := by
    rw [log_div (sub_pos.mpr hs.2).ne' pi_ne_zero,
      log_div pi_ne_zero (sub_pos.mpr hs.2).ne']
    ring
  rw [he] at hc
  calc
    _ ≤ 1-(1/π)*(2*log (cos (s/2))) := h₂
    _ ≤ 1+(2/π)*log (π/(π-s)) := by
      apply le_of_sub_nonneg
      have hp' : 0 ≤ (2/π : ℝ) := by positivity
      linear_combination mul_nonneg hp' (by linarith only [hc] :
        0 ≤ log (cos (s/2)) + log (π/(π-s)))
    _ ≤ legendreLog (π-s) := by
      unfold legendreLog
      have hm : 2/π ≤ 1 := (div_le_one pi_pos).mpr (by linarith only [pi_gt_three])
      linarith only [mul_le_mul_of_nonneg_right hm hL]

theorem rightMode_log_upper {s : ℝ} (hs : s ∈ Ioc (0:ℝ) π) :
    1 ≤ rightMode s ∧ rightMode s ≤ legendreLog s := by
  have h := leftMode_log_upper (s := π-s) ⟨sub_nonneg.mpr hs.2, sub_lt_self _ hs.1⟩
  rwa [show π-(π-s) = s by ring] at h

theorem leftMode_small_upper {s : ℝ} (hs : s ∈ Icc (0:ℝ) (π/2)) :
    leftMode s ≤ 2 := by
  have hs' : s < π := by linarith [hs.2, pi_pos]
  have hu := (leftMode_log_upper ⟨hs.1,hs'⟩).2
  have hdiv : π/(π-s) ≤ 2 := (div_le_iff₀ (sub_pos.mpr hs')).mpr (by linarith [hs.2])
  have hlog := log_le_log (div_pos pi_pos (sub_pos.mpr hs')) hdiv
  have h₂ := log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
  unfold legendreLog at hu
  linarith only [hu,hlog,h₂]

theorem rightMode_log_lower {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (π/2)) :
    legendreLog s ≤ 2*rightMode s := by
  have hs' : s < π := by linarith [hs.2, pi_pos]
  have h := (leftMode_sin_sec_bounds (s := π-s)
    ⟨sub_pos.mpr hs', sub_lt_self _ hs.1⟩).1
  have hsin : 0 < sin (s/2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs',pi_pos])
  rw [show (π-s)/2 = π/2-s/2 by ring, cos_pi_div_two_sub, log_pow, log_inv] at h
  change 1+(1/4)*(2 * -log (sin (s/2))) ≤ rightMode s at h
  have hl := log_le_log hsin (sin_le (by linarith [hs.1] : 0 ≤ s/2))
  rw [log_div hs.1.ne' (by norm_num)] at hl
  have hπ : log π - log 2 ≤ 1 := by
    rw [← log_div pi_ne_zero (by norm_num)]
    have h2 := log_le_sub_one_of_pos (div_pos pi_pos (by norm_num : (0:ℝ) < 2))
    linarith only [h2, pi_lt_four]
  unfold legendreLog
  rw [log_div pi_ne_zero hs.1.ne']
  linarith only [h, hl, hπ]

theorem kernel_log_diagonal {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (π/2)) :
    (π/4)*legendreLog s ≤ kernel s s ∧ kernel s s ≤ π*legendreLog s := by
  have hs' : s < π := by linarith [hs.2, pi_pos]
  have hl := (leftMode_log_upper ⟨hs.1.le, hs'⟩).1
  have hlu := leftMode_small_upper ⟨hs.1.le, hs.2⟩
  obtain ⟨hr, hu⟩ := rightMode_log_upper ⟨hs.1, hs'.le⟩
  have hlow := rightMode_log_lower hs
  rw [kernel_diagonal]
  constructor
  · calc
      _ ≤ (π/2)*rightMode s := by
        linear_combination (π/4) * hlow
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ π/2))
          ((by norm_num : (0:ℝ) ≤ 1).trans hr)
        simpa only [mul_one] using he
  · calc
      _ ≤ (π/2)*(2 : ℝ)*rightMode s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlu (by positivity)) (by linarith)
      _ = π*rightMode s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu pi_pos.le

theorem legendreLog_ge_one {s : ℝ} (hs : 0 < s) (hs' : s ≤ π) :
    1 ≤ legendreLog s :=
  le_add_of_nonneg_right (log_nonneg ((one_le_div hs).mpr hs'))

theorem leftMode_small_slope {s : ℝ} (hs : s ∈ Icc (0:ℝ) (π/2)) :
    |iteratedDeriv 1 leftMode s| ≤ s := by
  have hs₁ : s < π := by linarith [hs.2, pi_pos]
  rw [(leftMode_derivatives_closed ⟨hs.1,hs₁⟩).1]
  rcases eq_or_lt_of_le hs.1 with h | h
  · simp [← h, leftFirst]
  have hb := (leftMode_sin_sec_bounds ⟨h,hs₁⟩).2.2
  have hc := halfAngleCos_lower ⟨h.le,hs₁⟩
  have hc' : (1/2:ℝ) ≤ cos (s/2) := by
    refine le_trans ?_ hc
    apply (le_div_iff₀ pi_pos).mpr
    linarith [hs.2]
  have hcmp : tan (s/2) ≤ s := by
    rw [tan_eq_sin_div_cos]
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hc')).mpr
    calc
      _ ≤ s/2 := sin_le (by positivity)
      _ ≤ _ := by
        have hmul := mul_le_mul_of_nonneg_left hc' h.le
        linarith only [hmul]
  rw [abs_of_nonneg hb.1]
  calc
    _ ≤ (1/π)*tan (s/2) := hb.2
    _ ≤ (1/π)*s := mul_le_mul_of_nonneg_left hcmp (by positivity)
    _ ≤ s := by
      have hπ : (1/π:ℝ) ≤ 1 := (div_le_one pi_pos).mpr (by linarith [pi_gt_three])
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ h.le

theorem leftMode_uniform_closed :
    ∃ C > (0:ℝ), ∀ s ∈ Ico (0:ℝ) π, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |iteratedDeriv j leftMode s| ≤ C/(π-s)^j := by
  obtain ⟨B,hB,hbound⟩ := leftMode_uniform_derivative_bounds
  let A (j : ℕ) := |iteratedDeriv j leftMode 0| * π^j
  let C := B + A 1 + A 2 + A 3
  have hA (j : ℕ) : 0 ≤ A j := mul_nonneg (abs_nonneg _) (pow_nonneg pi_pos.le _)
  have hBC : B ≤ C := by dsimp [C]; linarith only [hA 1,hA 2,hA 3]
  refine ⟨C,hB.trans_le hBC,?_⟩
  intro s hs j hj hj'
  have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst s
    apply (le_div_iff₀ (pow_pos (by simpa only [sub_zero] using pi_pos) j)).mpr
    rw [sub_zero]
    change A j ≤ C
    rcases hcases with rfl | rfl | rfl
    all_goals dsimp [C]; linarith only [hB,hA 1,hA 2,hA 3]
  have hd := leftMode_derivatives_closed hs
  have hpow : 0 ≤ (π-s)^j := pow_nonneg (sub_pos.mpr hs.2).le _
  apply le_trans ?_ (div_le_div_of_nonneg_right hBC hpow)
  obtain ⟨h₁,h₂,h₃⟩ := hbound s ⟨h,hs.2⟩
  rcases hcases with rfl | rfl | rfl
  · simpa only [hd.1,pow_one] using h₁
  · simpa only [hd.2.1] using h₂
  · simpa only [hd.2.2] using h₃

theorem abs_right_iteratedDeriv (j : ℕ) (s : ℝ) :
    |iteratedDeriv j rightMode s| = |iteratedDeriv j leftMode (π-s)| := by
  rw [right_iteratedDeriv, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem kernel_local_uniform_bounds :
    ∃ C > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) (π/2),
      (∀ s ∈ Icc 0 t,
        |leftKernelBranch t s| + |iteratedDeriv 2 (leftKernelBranch t) s| +
            |iteratedDeriv 3 (leftKernelBranch t) s| ≤ C*legendreLog t ∧
        |iteratedDeriv 1 (leftKernelBranch t) s| ≤ C*legendreLog t*s) ∧
      (∀ s ∈ Icc t π,
        |rightKernelBranch t s| ≤ C*legendreLog s ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDeriv j (rightKernelBranch t) s| ≤ C/s^j) ∧
        (π/2 ≤ s → |iteratedDeriv 1 (rightKernelBranch t) s| ≤ C*(π-s))) := by
  obtain ⟨B,hB,hB'⟩ := leftMode_uniform_closed
  let C := (π/2)*(2+2*B)
  have hC : 0 < C := by dsimp [C]; positivity
  have hπC : π ≤ C := by dsimp [C]; nlinarith [mul_pos pi_pos hB]
  have hBC : π*B ≤ C := by dsimp [C]; linarith only [pi_pos]
  have hlocal {s : ℝ} (hs : s ∈ Icc (0:ℝ) (π/2)) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
      |iteratedDeriv j leftMode s| ≤ B := by
    have hs' : s < π := by linarith [hs.2,pi_pos]
    have hb := hB' s ⟨hs.1,hs'⟩ j hj hj'
    refine hb.trans ((div_le_iff₀ (pow_pos (sub_pos.mpr hs') _)).mpr ?_)
    have hden : 1 ≤ (π-s)^j := one_le_pow₀ (by linarith [hs.2,pi_gt_three])
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hden hB.le
  refine ⟨C,hC,?_⟩
  intro t ht
  have ht' : t < π := by linarith [ht.2,pi_pos]
  have hLt := (by norm_num : (0:ℝ) < 1).trans_le (legendreLog_ge_one ht.1 ht'.le)
  have hL := leftMode_small_upper ⟨ht.1.le,ht.2⟩
  have hL₀ : 0 ≤ leftMode t := (by norm_num : (0:ℝ) ≤ 1).trans
    (leftMode_log_upper ⟨ht.1.le,ht'⟩).1
  have hR := rightMode_log_upper ⟨ht.1,ht'.le⟩
  have hR₀ : 0 ≤ rightMode t := (by norm_num : (0:ℝ) ≤ 1).trans hR.1
  constructor
  · intro s hs
    have hs' : s ∈ Icc (0:ℝ) (π/2) := ⟨hs.1,hs.2.trans ht.2⟩
    have hv := leftMode_small_upper hs'
    have hv₀ : 0 ≤ leftMode s := (by norm_num : (0:ℝ) ≤ 1).trans
      (leftMode_log_upper ⟨hs.1,by linarith [hs'.2,pi_pos]⟩).1
    have h₂ := hlocal hs' (j := 2) (by norm_num) (by norm_num)
    have h₃ := hlocal hs' (j := 3) (by norm_num) (by norm_num)
    have h₁ := leftMode_small_slope hs'
    simp only [iteratedDeriv_leftKernelBranch, leftKernelBranch, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ π/2), abs_of_nonneg hR₀, abs_of_nonneg hv₀]
    constructor
    · calc
        _ = ((π/2)*rightMode t) *
          (leftMode s + |iteratedDeriv 2 leftMode s| + |iteratedDeriv 3 leftMode s|) := by ring
        _ ≤ ((π/2)*legendreLog t) * (2+2*B) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR.2 (by positivity))
            (by linarith only [hv,h₂,h₃]) (by positivity) (by positivity)
        _ = C*legendreLog t := by dsimp [C]; ring
    · calc
        _ ≤ ((π/2)*legendreLog t)*s :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR.2 (by positivity)) h₁ (by positivity) (by positivity)
        _ ≤ C*legendreLog t*s :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hπC,pi_pos]) hLt.le) hs.1
  · intro s hs
    have hs' : s ∈ Ioc (0:ℝ) π := ⟨ht.1.trans_le hs.1,hs.2⟩
    have hRs := rightMode_log_upper hs'
    have hRs₀ : 0 ≤ rightMode s := (by norm_num : (0:ℝ) ≤ 1).trans hRs.1
    have hBp : (π/2)*leftMode t ≤ π := by nlinarith [mul_le_mul_of_nonneg_left hL pi_pos.le]
    have hsref : π-s ∈ Ico (0:ℝ) π := ⟨sub_nonneg.mpr hs.2,sub_lt_self _ hs'.1⟩
    simp only [iteratedDeriv_rightKernelBranch, rightKernelBranch, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ π/2), abs_of_nonneg hL₀, abs_of_nonneg hRs₀,
      abs_right_iteratedDeriv]
    refine ⟨?_,?_,?_⟩
    · exact mul_le_mul (hBp.trans hπC) hRs.2 hRs₀ hC.le
    · intro j hj hj'
      have hb := hB' (π-s) hsref j hj hj'
      rw [show π-(π-s) = s by ring] at hb
      calc
        _ ≤ π*(B/s^j) := mul_le_mul hBp hb (abs_nonneg _) pi_pos.le
        _ = π*B/s^j := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hBC (pow_nonneg hs'.1.le _)
    · intro h
      have hb := leftMode_small_slope (s := π-s) ⟨sub_nonneg.mpr hs.2, by linarith⟩
      exact mul_le_mul (hBp.trans hπC) hb (abs_nonneg _) hC.le

end
end PersymmetricExtremals.Chains.SineContinuum.LegendreForm
