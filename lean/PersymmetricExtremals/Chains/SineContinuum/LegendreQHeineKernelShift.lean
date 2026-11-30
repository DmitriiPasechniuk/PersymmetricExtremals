import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineWeightRatio
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! The translated Heine kernel and its increasing ratio. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

def legendreHeineShiftedKernel (u t : ℝ) : ℝ := (sqrt (4*sinh (u+t/2)*sinh (t/2)))⁻¹

theorem legendreHeineKernel_shift_identity (u t : ℝ) :
    2*cosh (u+t)-2*cosh u = 4*sinh (u+t/2)*sinh (t/2) := by
  have hA : (u+t/2)+t/2 = u+t := by ring
  have hB : (u+t/2)-t/2 = u := by ring
  calc
    _ = 2*cosh ((u+t/2)+t/2)-2*cosh ((u+t/2)-t/2) := by rw [hA,hB]
    _ = _ := by rw [cosh_add,cosh_sub]; ring

theorem legendreHeineKernel_shift (u t : ℝ) :
    legendreHeineKernel u (u+t) = legendreHeineShiftedKernel u t := by
  rw [legendreHeineKernel,legendreHeineShiftedKernel,legendreHeineKernel_shift_identity]

theorem legendreHeineShiftedKernel_pos {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    0 < legendreHeineShiftedKernel u t := by
  rw [← legendreHeineKernel_shift]
  exact legendreHeineKernel_pos hu (by linarith)

theorem legendreHeineTransform_shift (r : ℝ → ℝ) (u : ℝ) :
    legendreHeineTransform r u = ∫ t in Ioi 0, r (u+t)*legendreHeineShiftedKernel u t := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft u
  have hMap : Measure.map e volume = volume := map_add_left_eq_self _ _
  have hPre : e ⁻¹' Ioi u = Ioi 0 := by ext t; change (u < u+t) ↔ 0 < t; constructor <;> intro h <;> linarith
  have h := setIntegral_map_equiv (μ := volume) e (fun s => r s*legendreHeineKernel u s) (Ioi u)
  rw [hMap,hPre] at h
  simpa only [show ∀ t, e t = u+t from fun _ => rfl,legendreHeineKernel_shift,legendreHeineTransform] using h

theorem legendreHeineTransform_shift_integrable (r : ℝ → ℝ) (u : ℝ) :
    IntegrableOn (fun s => r s*legendreHeineKernel u s) (Ioi u) ↔
      IntegrableOn (fun t => r (u+t)*legendreHeineShiftedKernel u t) (Ioi 0) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft u
  have hMap : Measure.map e volume = volume := map_add_left_eq_self _ _
  have hPre : e ⁻¹' Ioi u = Ioi 0 := by ext t; change (u < u+t) ↔ 0 < t; constructor <;> intro h <;> linarith
  have h := e.measurableEmbedding.integrableOn_map_iff (μ := volume)
    (f := fun s => r s*legendreHeineKernel u s) (s := Ioi u)
  rw [hMap,hPre] at h
  simpa only [show ∀ t, e t = u+t from fun _ => rfl,legendreHeineKernel_shift,Function.comp_def] using h

theorem legendreHeineShiftedKernel_ratio {u₁ u₂ t : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (ht : 0 < t) :
    legendreHeineShiftedKernel u₂ t / legendreHeineShiftedKernel u₁ t =
      sqrt (sinh (u₁+t/2)/sinh (u₂+t/2)) := by
  have h₁ : 0 < sinh (u₁+t/2) := sinh_pos_iff.mpr (by linarith)
  have h₂ : 0 < sinh (u₂+t/2) := sinh_pos_iff.mpr (by linarith)
  have ht' : 0 < sinh (t/2) := sinh_pos_iff.mpr (by linarith)
  rw [legendreHeineShiftedKernel,legendreHeineShiftedKernel,inv_div_inv,
    ← sqrt_div (show 0 ≤ 4*sinh (u₁+t/2)*sinh (t/2) by positivity)]
  congr 1
  field_simp [h₂.ne',ht'.ne']

theorem legendreHeineShiftedKernel_log_ratio_hasDerivAt {u₁ u₂ t : ℝ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (ht : 0 < t) :
    HasDerivAt (fun s => log (legendreHeineShiftedKernel u₂ s/legendreHeineShiftedKernel u₁ s))
      ((heineCoth (u₁+t/2)-heineCoth (u₂+t/2))/4) t := by
  let f (u s : ℝ) := sinh (u+s/2)
  have hPos (u s : ℝ) (hu : 0 < u) (hs : 0 < s) : 0 < f u s := sinh_pos_iff.mpr (by linarith)
  have hDeriv (u : ℝ) (hu : 0 < u) : HasDerivAt (fun s => log (f u s)) (heineCoth (u+t/2)/2) t := by
    have h := (((hasDerivAt_id t).div_const (2:ℝ)).const_add u).sinh.log (hPos u t hu ht).ne'
    simpa [f,heineCoth,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h
  have h := ((hDeriv u₁ hu₁).sub (hDeriv u₂ hu₂)).div_const (2:ℝ)
  have hEq : (fun s => (log (f u₁ s)-log (f u₂ s))/2) =ᶠ[𝓝 t]
      fun s => log (legendreHeineShiftedKernel u₂ s/legendreHeineShiftedKernel u₁ s) :=
    (show ∀ᶠ s in 𝓝 t, 0 < s from Ioi_mem_nhds ht).mono (fun s hs => by
      change (log (f u₁ s)-log (f u₂ s))/2 = log (legendreHeineShiftedKernel u₂ s/legendreHeineShiftedKernel u₁ s)
      rw [legendreHeineShiftedKernel_ratio hu₁ hu₂ hs]
      change (log (f u₁ s)-log (f u₂ s))/2 = log (sqrt (f u₁ s/f u₂ s))
      rw [log_sqrt (div_pos (hPos u₁ s hu₁ hs) (hPos u₂ s hu₂ hs)).le,
        log_div (hPos u₁ s hu₁ hs).ne' (hPos u₂ s hu₂ hs).ne'])
  convert h.congr_of_eventuallyEq hEq.symm using 1
  ring

theorem legendreHeineShiftedKernel_ratio_strictMono {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu : u₁ < u₂) :
    StrictMonoOn (fun t => legendreHeineShiftedKernel u₂ t/legendreHeineShiftedKernel u₁ t) (Ioi 0) := by
  have hu₂ := hu₁.trans hu
  have h : StrictMonoOn (fun t => log (legendreHeineShiftedKernel u₂ t/legendreHeineShiftedKernel u₁ t))
      (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ))
    · exact fun t ht => (legendreHeineShiftedKernel_log_ratio_hasDerivAt hu₁ hu₂ ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(legendreHeineShiftedKernel_log_ratio_hasDerivAt hu₁ hu₂ ht).deriv]
      have hC := heineCoth_strictAnti (add_pos hu₁ (half_pos ht))
        (add_pos hu₂ (half_pos ht)) (show u₁+t/2 < u₂+t/2 by linarith)
      exact div_pos (sub_pos.mpr hC) (by norm_num)
  intro s hs t ht hst
  have hp (z : ℝ) (hz : 0 < z) :=
    div_pos (legendreHeineShiftedKernel_pos hu₂ hz) (legendreHeineShiftedKernel_pos hu₁ hz)
  exact (log_lt_log_iff (hp s hs) (hp t ht)).mp (h hs ht hst)

end

end PersymmetricExtremals.Chains.SineContinuum
