import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineKernelShift
import Mathlib.Analysis.Convex.Function

/-! The probability densities and likelihood ratio for the Heine comparison. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Real Set

theorem heine_setIntegral_pos {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hp : ∀ t ∈ Ioi 0, 0 < f t) : 0 < ∫ t in Ioi 0, f t := by
  have hSupp : Function.support f ∩ Ioi 0 = Ioi 0 := inter_eq_right.mpr (fun t ht =>
    Function.mem_support.mpr (hp t ht).ne')
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] f :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => (hp t ht).le)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hNonneg hi,hSupp,Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem legendreHeineTransform_pos {r : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hr : ∀ s ∈ Ioi 0, 0 < r s)
    (hi : IntegrableOn (fun s => r s*legendreHeineKernel u s) (Ioi u)) :
    0 < legendreHeineTransform r u := by
  rw [legendreHeineTransform_shift]
  exact heine_setIntegral_pos ((legendreHeineTransform_shift_integrable r u).1 hi)
    (fun t ht => mul_pos (hr (u+t) (add_pos hu ht)) (legendreHeineShiftedKernel_pos hu ht))

def legendreHeineDensity (r : ℝ → ℝ) (u t : ℝ) : ℝ :=
  r (u+t)*legendreHeineShiftedKernel u t/legendreHeineTransform r u

theorem legendreHeineDensity_integral {r : ℝ → ℝ} {u : ℝ}
    (hp : legendreHeineTransform r u ≠ 0) : ∫ t in Ioi 0, legendreHeineDensity r u t = 1 := by
  simp_rw [legendreHeineDensity]
  rw [integral_div,← legendreHeineTransform_shift,div_self hp]

theorem heine_logConvex_translated_ratio_mono {r : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hu₁ : 0 < u₁) (hu : u₁ < u₂) (hr : ∀ t ∈ Ioi 0, 0 < r t)
    (hc : ConvexOn ℝ (Ioi 0) (fun t => log (r t))) :
    MonotoneOn (fun t => r (u₂+t)/r (u₁+t)) (Ioi 0) := by
  intro s hs t ht hst
  have hu₂ := hu₁.trans hu
  let d := (u₂+t)-(u₁+s)
  let α := (u₂-u₁)/d
  let β := (t-s)/d
  have hd : 0 < d := by dsimp [d]; linarith
  have ha : 0 ≤ α := div_nonneg (sub_nonneg.mpr hu.le) hd.le
  have hb : 0 ≤ β := div_nonneg (sub_nonneg.mpr hst) hd.le
  have hab : α+β = 1 := by
    change (u₂-u₁)/d+(t-s)/d = 1
    rw [← add_div]
    apply (div_eq_iff hd.ne').2
    dsimp [d]
    ring
  have hst₁ : α*(u₁+s)+β*(u₂+t) = u₁+t := by
    dsimp [α,β]
    field_simp [hd.ne']
    dsimp [d]
    ring
  have hst₂ : β*(u₁+s)+α*(u₂+t) = u₂+s := by
    dsimp [α,β]
    field_simp [hd.ne']
    dsimp [d]
    ring
  have h₁ := hc.2 (show u₁+s ∈ Ioi 0 from add_pos hu₁ hs) (show u₂+t ∈ Ioi 0 from add_pos hu₂ ht) ha hb hab
  have h₂ := hc.2 (show u₁+s ∈ Ioi 0 from add_pos hu₁ hs) (show u₂+t ∈ Ioi 0 from add_pos hu₂ ht)
    hb ha (by rwa [add_comm])
  simp only [smul_eq_mul,hst₁] at h₁
  simp only [smul_eq_mul,hst₂] at h₂
  have hsum : log (r (u₁+t))+log (r (u₂+s)) ≤ log (r (u₁+s))+log (r (u₂+t)) := by
    calc
      _ ≤ (α*log (r (u₁+s))+β*log (r (u₂+t)))+(β*log (r (u₁+s))+α*log (r (u₂+t))) := add_le_add h₁ h₂
      _ = _ := by linear_combination (log (r (u₁+s))+log (r (u₂+t)))*hab
  have hp₁ (z : ℝ) (hz : 0 < z) := hr (u₁+z) (add_pos hu₁ hz)
  have hp₂ (z : ℝ) (hz : 0 < z) := hr (u₂+z) (add_pos hu₂ hz)
  apply (log_le_log_iff (div_pos (hp₂ s hs) (hp₁ s hs)) (div_pos (hp₂ t ht) (hp₁ t ht))).1
  rw [log_div (hp₂ s hs).ne' (hp₁ s hs).ne',log_div (hp₂ t ht).ne' (hp₁ t ht).ne']
  linarith

theorem legendreHeineDensity_ratio {r : ℝ → ℝ} {u₁ u₂ t : ℝ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (ht : 0 < t) (hr : 0 < r (u₁+t))
    (h₁ : 0 < legendreHeineTransform r u₁) (h₂ : 0 < legendreHeineTransform r u₂) :
    legendreHeineDensity r u₂ t/legendreHeineDensity r u₁ t =
      (legendreHeineTransform r u₁/legendreHeineTransform r u₂)*(r (u₂+t)/r (u₁+t))*
        sqrt (sinh (u₁+t/2)/sinh (u₂+t/2)) := by
  rw [← legendreHeineShiftedKernel_ratio hu₁ hu₂ ht,legendreHeineDensity,legendreHeineDensity]
  field_simp [h₁.ne',h₂.ne',hr.ne',(legendreHeineShiftedKernel_pos hu₁ ht).ne']

theorem legendreHeineDensity_ratio_strictMono {r : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hu₁ : 0 < u₁) (hu : u₁ < u₂) (hr : ∀ t ∈ Ioi 0, 0 < r t)
    (hc : ConvexOn ℝ (Ioi 0) (fun t => log (r t)))
    (h₁ : 0 < legendreHeineTransform r u₁) (h₂ : 0 < legendreHeineTransform r u₂) :
    StrictMonoOn (fun t => legendreHeineDensity r u₂ t/legendreHeineDensity r u₁ t) (Ioi 0) := by
  have hu₂ := hu₁.trans hu
  have hp (u z : ℝ) (hu : 0 < u) (hz : 0 < z) := hr (u+z) (add_pos hu hz)
  intro s hs t ht hst
  dsimp only
  rw [legendreHeineDensity_ratio hu₁ hu₂ hs (hp _ _ hu₁ hs) h₁ h₂,
    legendreHeineDensity_ratio hu₁ hu₂ ht (hp _ _ hu₁ ht) h₁ h₂,
    ← legendreHeineShiftedKernel_ratio hu₁ hu₂ hs,← legendreHeineShiftedKernel_ratio hu₁ hu₂ ht]
  apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
  · exact mul_le_mul_of_nonneg_left (heine_logConvex_translated_ratio_mono hu₁ hu hr hc hs ht hst.le) (div_pos h₁ h₂).le
  · exact legendreHeineShiftedKernel_ratio_strictMono hu₁ hu hs ht hst
  · exact (div_pos (legendreHeineShiftedKernel_pos hu₂ hs) (legendreHeineShiftedKernel_pos hu₁ hs)).le
  · exact mul_pos (div_pos h₁ h₂) (div_pos (hp _ _ hu₂ ht) (hp _ _ hu₁ ht))

end

end PersymmetricExtremals.Chains.SineContinuum
