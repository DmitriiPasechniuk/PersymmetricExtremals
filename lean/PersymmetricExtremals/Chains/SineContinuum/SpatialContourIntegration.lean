import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section

/-- Cauchy's theorem on a half-strip whose integrand is continuous at the two
lower corners. The integrals along the vertical sides are taken upward. -/
theorem integral_boundary_halfStrip {f : ℂ → ℂ} {b : ℝ} (hb : 0 < b)
    (hcont : ContinuousOn f (Icc 0 b ×ℂ Ici 0))
    (hdiff : DifferentiableOn ℂ f (Ioo 0 b ×ℂ Ioi 0))
    (hleft : IntegrableOn (fun t : ℝ => f ((t : ℂ) * I)) (Ioi 0))
    (hright : IntegrableOn (fun t : ℝ => f ((b : ℂ) + (t : ℂ) * I)) (Ioi 0))
    (htop : Tendsto (fun t : ℝ => ∫ x in (0 : ℝ)..b, f ((x : ℂ) + (t : ℂ) * I))
      atTop (𝓝 0)) :
    (∫ x in (0 : ℝ)..b, f (x : ℂ)) +
      I * (∫ t in Ioi (0 : ℝ), f ((b : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in Ioi (0 : ℝ), f ((t : ℂ) * I)) = 0 := by
  let g (T : ℝ) := (∫ x in (0 : ℝ)..b, f (x : ℂ)) -
    (∫ x in (0 : ℝ)..b, f ((x : ℂ) + (T : ℂ) * I)) +
    I * (∫ t in (0 : ℝ)..T, f ((b : ℂ) + (t : ℂ) * I)) -
    I * (∫ t in (0 : ℝ)..T, f ((t : ℂ) * I))
  have hG : g =ᶠ[atTop] 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    let w : ℂ := ⟨b, T⟩
    have hc : ContinuousOn f (Icc 0 b ×ℂ Icc 0 T) :=
      hcont.mono (fun _ x => ⟨x.1, x.2.1⟩)
    have hd : DifferentiableOn ℂ f (Ioo 0 b ×ℂ Ioo 0 T) :=
      hdiff.mono (fun _ x => ⟨x.1, x.2.1⟩)
    have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      f 0 w (by simpa [w, uIcc_of_le hb.le, uIcc_of_le hT] using hc)
      (by simpa [w, min_eq_left hb.le, max_eq_right hb.le, min_eq_left hT, max_eq_right hT] using hd)
    simpa [g, w, smul_eq_mul] using h
  have hR := intervalIntegral_tendsto_integral_Ioi 0 hright tendsto_id
  have hL := intervalIntegral_tendsto_integral_Ioi 0 hleft tendsto_id
  have hb0 : Tendsto (fun _ : ℝ => ∫ x in (0 : ℝ)..b, f (x : ℂ)) atTop
      (𝓝 (∫ x in (0 : ℝ)..b, f (x : ℂ))) := tendsto_const_nhds
  have hlim := ((hb0.sub htop).add (hR.const_mul I)).sub (hL.const_mul I)
  exact tendsto_nhds_unique (show Tendsto g atTop _ by simpa only [g, sub_zero, id_eq] using hlim)
    (tendsto_const_nhds.congr' hG.symm)

theorem halfStrip_top_integral_tendsto_zero {f : ℂ → ℂ} {b : ℝ} (hb : 0 ≤ b)
    {bound : ℝ → ℝ} (hbound : Tendsto bound atTop (𝓝 0))
    (h : ∀ᶠ t : ℝ in atTop, ∀ x ∈ Icc 0 b, ‖f ((x : ℂ) + (t : ℂ) * I)‖ ≤ bound t) :
    Tendsto (fun t : ℝ => ∫ x in (0 : ℝ)..b, f ((x : ℂ) + (t : ℂ) * I)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_mul] using hbound.mul_const b)
  filter_upwards [h] with t ht
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := b) (C := bound t) (f := fun x => f ((x : ℂ) + (t : ℂ) * I))
    (by rw [uIoc_of_le hb]; exact fun _ hx => ht _ (Ioc_subset_Icc_self hx))
  simpa only [sub_zero, abs_of_nonneg hb] using hi

end
end PersymmetricExtremals.Chains.SineContinuum
