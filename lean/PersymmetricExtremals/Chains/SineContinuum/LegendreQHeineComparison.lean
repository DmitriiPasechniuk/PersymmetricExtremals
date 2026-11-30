import PersymmetricExtremals.Chains.SineContinuum.HeineCovariance
import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineLikelihood

/-! Comparison of two Heine transforms by the shifted probability densities. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Real Set

private theorem heine_density_continuousOn {r : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hr : ContinuousOn r (Ioi 0)) : ContinuousOn (legendreHeineDensity r u) (Ioi 0) := by
  have ht : ContinuousOn (fun t : ℝ => r (u+t)) (Ioi 0) :=
    hr.comp (by fun_prop) (fun t ht => add_pos hu ht)
  have hk : ContinuousOn (legendreHeineShiftedKernel u) (Ioi 0) := by
    unfold legendreHeineShiftedKernel
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht
    exact (sqrt_pos.mpr (mul_pos (mul_pos (by norm_num)
      (sinh_pos_iff.mpr (by change 0 < t at ht; linarith)))
      (sinh_pos_iff.mpr (by change 0 < t at ht; linarith)))).ne'
  exact (ht.mul hk).div_const _

private theorem heine_density_mul_integrable {φ l : ℝ → ℝ} {C : ℝ}
    (hl : IntegrableOn l (Ioi 0)) (hφl : ContinuousOn (fun t => φ t*l t) (Ioi 0))
    (hp : ∀ t ∈ Ioi 0, 0 ≤ l t) (hφ : ∀ t ∈ Ioi 0, 0 ≤ φ t ∧ φ t ≤ C) :
    IntegrableOn (fun t => φ t*l t) (Ioi 0) := by
  apply (hl.const_mul C).mono_nonneg (hφl.aestronglyMeasurable measurableSet_Ioi)
  · exact (ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun t ht => mul_nonneg (hφ t ht).1 (hp t ht))
  · exact (ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun t ht => mul_le_mul_of_nonneg_right (hφ t ht).2 (hp t ht))

theorem legendreHeineTransform_comparison {r₁ r₂ : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hu₁ : 0 < u₁) (hu : u₁ < u₂)
    (hp₁ : ∀ s ∈ Ioi 0, 0 < r₁ s) (hp₂ : ∀ s ∈ Ioi 0, 0 < r₂ s)
    (hc₁ : ContinuousOn r₁ (Ioi 0)) (hc₂ : ContinuousOn r₂ (Ioi 0))
    (hI₁ : ∀ u ∈ Ioi 0, IntegrableOn (fun s => r₁ s*legendreHeineKernel u s) (Ioi u))
    (hI₂ : ∀ u ∈ Ioi 0, IntegrableOn (fun s => r₂ s*legendreHeineKernel u s) (Ioi u))
    (hconv : ConvexOn ℝ (Ioi 0) (fun s => log (r₁ s)))
    (hanti : StrictAntiOn (fun s => r₂ s/r₁ s) (Ioi 0)) :
    let l₁ := legendreHeineDensity r₁ u₁
    let l₂ := legendreHeineDensity r₁ u₂
    let φ (t : ℝ) := r₂ (u₁+t)/r₁ (u₁+t)
    let ψ (t : ℝ) := r₂ (u₂+t)/r₁ (u₂+t)
    (∀ t ∈ Ioi 0, 0 < l₁ t ∧ 0 < l₂ t) ∧
    (∫ t in Ioi 0, l₁ t) = 1 ∧ (∫ t in Ioi 0, l₂ t) = 1 ∧
    StrictMonoOn (fun t => l₂ t/l₁ t) (Ioi 0) ∧
    StrictAntiOn φ (Ioi 0) ∧ (∀ t ∈ Ioi 0, |φ t| ≤ r₂ u₁/r₁ u₁) ∧
    legendreHeineTransform r₂ u₂/legendreHeineTransform r₁ u₂ = (∫ t in Ioi 0, ψ t*l₂ t) ∧
    (∫ t in Ioi 0, ψ t*l₂ t) < (∫ t in Ioi 0, φ t*l₂ t) ∧
    (∫ t in Ioi 0, φ t*l₂ t) ≤ (∫ t in Ioi 0, φ t*l₁ t) ∧
    (∫ t in Ioi 0, φ t*l₁ t) = legendreHeineTransform r₂ u₁/legendreHeineTransform r₁ u₁ := by
  let l (u : ℝ) := legendreHeineDensity r₁ u
  let rat (u t : ℝ) := r₂ (u+t)/r₁ (u+t)
  have hu₂ := hu₁.trans hu
  have hr (u : ℝ) (hu : 0 < u) := legendreHeineTransform_pos hu hp₁ (hI₁ u hu)
  have hl (u : ℝ) (hu : 0 < u) : IntegrableOn (l u) (Ioi 0) :=
    ((legendreHeineTransform_shift_integrable r₁ u).1 (hI₁ u hu)).div_const _
  have hlpos (u t : ℝ) (hu : 0 < u) (ht : 0 < t) : 0 < l u t :=
    div_pos (mul_pos (hp₁ (u+t) (add_pos hu ht)) (legendreHeineShiftedKernel_pos hu ht)) (hr u hu)
  have hRatC (u : ℝ) (hu : 0 < u) : ContinuousOn (rat u) (Ioi 0) :=
    (hc₂.div hc₁ (fun s hs => (hp₁ s hs).ne')).comp (by fun_prop) (fun t ht => add_pos hu ht)
  have hRatA (u : ℝ) (hu : 0 < u) : StrictAntiOn (rat u) (Ioi 0) := by
    intro s hs t ht hst
    exact hanti (add_pos hu hs) (add_pos hu ht) (by linarith)
  have hRatB (u t : ℝ) (hu : 0 < u) (ht : 0 < t) : 0 < rat u t ∧ rat u t ≤ r₂ u/r₁ u := by
    exact ⟨div_pos (hp₂ (u+t) (add_pos hu ht)) (hp₁ (u+t) (add_pos hu ht)),
      (hanti hu (add_pos hu ht) (by linarith)).le⟩
  have hWeighted (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      IntegrableOn (fun t => rat u t*l v t) (Ioi 0) :=
    heine_density_mul_integrable (hl v hv) ((hRatC u hu).mul (heine_density_continuousOn hv hc₁))
      (fun t ht => (hlpos v t hv ht).le) (fun t ht => ⟨(hRatB u t hu ht).1.le,(hRatB u t hu ht).2⟩)
  have hWeighted_eq (u t : ℝ) (hu : 0 < u) (ht : t ∈ Ioi 0) :
      r₂ (u+t)*legendreHeineShiftedKernel u t/legendreHeineTransform r₁ u = rat u t*l u t := by
    dsimp [l,rat,legendreHeineDensity]
    field_simp [(hp₁ (u+t) (add_pos hu ht)).ne',(hr u hu).ne']
  have hDiagonal (u : ℝ) (hu : 0 < u) : IntegrableOn (fun t => rat u t*l u t) (Ioi 0) := by
    have hScaled : IntegrableOn
        (fun t => r₂ (u+t)*legendreHeineShiftedKernel u t/legendreHeineTransform r₁ u) (Ioi 0) :=
      ((legendreHeineTransform_shift_integrable r₂ u).1 (hI₂ u hu)).div_const _
    exact hScaled.congr_fun (fun t ht => hWeighted_eq u t hu ht) measurableSet_Ioi
  have hMean (u : ℝ) (hu : 0 < u) :
      (∫ t in Ioi 0, rat u t*l u t) = legendreHeineTransform r₂ u/legendreHeineTransform r₁ u := by
    rw [legendreHeineTransform_shift r₂ u,← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hWeighted_eq u t hu ht).symm)
  have hStrict : (∫ t in Ioi 0, rat u₂ t*l u₂ t) < (∫ t in Ioi 0, rat u₁ t*l u₂ t) := by
    have hi := (hWeighted u₁ u₂ hu₁ hu₂).sub (hDiagonal u₂ hu₂)
    have hpos := heine_setIntegral_pos hi (fun t ht => sub_pos.mpr (mul_lt_mul_of_pos_right
      (hanti (add_pos hu₁ ht) (add_pos hu₂ ht) (by linarith)) (hlpos u₂ t hu₂ ht)))
    change 0 < ∫ t in Ioi 0, rat u₁ t*l u₂ t-rat u₂ t*l u₂ t at hpos
    rw [integral_sub (hWeighted u₁ u₂ hu₁ hu₂) (hDiagonal u₂ hu₂)] at hpos
    exact sub_pos.mp hpos
  have hm₁ := legendreHeineDensity_integral (hr u₁ hu₁).ne'
  have hm₂ := legendreHeineDensity_integral (hr u₂ hu₂).ne'
  have hLike := legendreHeineDensity_ratio_strictMono hu₁ hu hp₁ hconv (hr u₁ hu₁) (hr u₂ hu₂)
  have hCov := opposite_monotone_covariance (fun t ht => hlpos u₁ t hu₁ ht)
    (hRatA u₁ hu₁).antitoneOn hLike.monotoneOn (hl u₁ hu₁) (hl u₂ hu₂)
    (hDiagonal u₁ hu₁) (hWeighted u₁ u₂ hu₁ hu₂) hm₁ hm₂
  exact ⟨fun t ht => ⟨hlpos u₁ t hu₁ ht,hlpos u₂ t hu₂ ht⟩,hm₁,hm₂,hLike,hRatA u₁ hu₁,
    fun t ht => (abs_of_pos (hRatB u₁ t hu₁ ht).1).symm ▸ (hRatB u₁ t hu₁ ht).2,
    (hMean u₂ hu₂).symm,hStrict,hCov,hMean u₁ hu₁⟩

theorem legendreHeineTransform_ratio_strictAnti {r₁ r₂ : ℝ → ℝ}
    (hp₁ : ∀ s ∈ Ioi 0, 0 < r₁ s) (hp₂ : ∀ s ∈ Ioi 0, 0 < r₂ s)
    (hc₁ : ContinuousOn r₁ (Ioi 0)) (hc₂ : ContinuousOn r₂ (Ioi 0))
    (hI₁ : ∀ u ∈ Ioi 0, IntegrableOn (fun s => r₁ s*legendreHeineKernel u s) (Ioi u))
    (hI₂ : ∀ u ∈ Ioi 0, IntegrableOn (fun s => r₂ s*legendreHeineKernel u s) (Ioi u))
    (hconv : ConvexOn ℝ (Ioi 0) (fun s => log (r₁ s)))
    (hanti : StrictAntiOn (fun s => r₂ s/r₁ s) (Ioi 0)) :
    StrictAntiOn (fun u => legendreHeineTransform r₂ u/legendreHeineTransform r₁ u) (Ioi 0) := by
  intro u₁ hu₁ u₂ _ hu
  obtain ⟨_,_,_,_,_,_,h₂,hs,hcov,h₁⟩ :=
    legendreHeineTransform_comparison hu₁ hu hp₁ hp₂ hc₁ hc₂ hI₁ hI₂ hconv hanti
  calc
    _ = _ := h₂
    _ < _ := hs
    _ ≤ _ := hcov
    _ = _ := h₁

end

end PersymmetricExtremals.Chains.SineContinuum
