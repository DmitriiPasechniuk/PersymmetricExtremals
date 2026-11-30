import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Chebyshev's covariance inequality for two probability densities. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Set

theorem opposite_monotone_covariance {φ p₁ p₂ : ℝ → ℝ}
    (hp₁ : ∀ t ∈ Ioi 0, 0 < p₁ t)
    (hφ : AntitoneOn φ (Ioi 0))
    (hRatio : MonotoneOn (fun t => p₂ t / p₁ t) (Ioi 0))
    (hi₁ : IntegrableOn p₁ (Ioi 0)) (hi₂ : IntegrableOn p₂ (Ioi 0))
    (hφ₁ : IntegrableOn (fun t => φ t * p₁ t) (Ioi 0))
    (hφ₂ : IntegrableOn (fun t => φ t * p₂ t) (Ioi 0))
    (hm₁ : ∫ t in Ioi 0, p₁ t = 1) (hm₂ : ∫ t in Ioi 0, p₂ t = 1) :
    (∫ t in Ioi 0, φ t * p₂ t) ≤ ∫ t in Ioi 0, φ t * p₁ t := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let f₁ (t : ℝ) := φ t * p₁ t
  let f₂ (t : ℝ) := φ t * p₂ t
  let a (z : ℝ × ℝ) := f₂ z.1 * p₁ z.2 + p₁ z.1 * f₂ z.2
  let b (z : ℝ × ℝ) := f₁ z.1 * p₂ z.2 + p₂ z.1 * f₁ z.2
  have ha : Integrable a (μ.prod μ) := (hφ₂.mul_prod hi₁).add (hi₁.mul_prod hφ₂)
  have hb : Integrable b (μ.prod μ) := (hφ₁.mul_prod hi₂).add (hi₂.mul_prod hφ₁)
  have hPoint {t s : ℝ} (ht : t ∈ Ioi 0) (hs : s ∈ Ioi 0) (hts : t ≤ s) :
      a (t,s) ≤ b (t,s) := by
    have hφts := sub_nonneg.mpr (hφ ht hs hts)
    have hCross := (div_le_div_iff₀ (hp₁ t ht) (hp₁ s hs)).mp (hRatio ht hs hts)
    have h := mul_nonpos_of_nonneg_of_nonpos hφts (sub_nonpos.mpr hCross)
    dsimp [a,b,f₁,f₂]
    nlinarith only [h]
  have hAE : a ≤ᵐ[μ.prod μ] b := by
    change ∀ᵐ z ∂μ.prod μ, a z ≤ b z
    rw [show μ.prod μ = (volume.prod volume).restrict (Ioi 0 ×ˢ Ioi 0) by
      unfold μ; rw [Measure.prod_restrict]]
    apply (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).2
    apply ae_of_all
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    rcases le_total t s with hts | hst
    · exact hPoint ht hs hts
    · simpa [a,b,mul_comm,mul_left_comm,add_comm] using hPoint hs ht hst
  have hInt := integral_mono_ae ha hb hAE
  dsimp only [a,b] at hInt
  rw [integral_add (hφ₂.mul_prod hi₁) (hi₁.mul_prod hφ₂),
    integral_add (hφ₁.mul_prod hi₂) (hi₂.mul_prod hφ₁),
    integral_prod_mul (μ := μ) (ν := μ) f₂ p₁, integral_prod_mul (μ := μ) (ν := μ) p₁ f₂,
    integral_prod_mul (μ := μ) (ν := μ) f₁ p₂, integral_prod_mul (μ := μ) (ν := μ) p₂ f₁] at hInt
  change (∫ t in Ioi 0, f₂ t) * (∫ t in Ioi 0, p₁ t) +
    (∫ t in Ioi 0, p₁ t) * (∫ t in Ioi 0, f₂ t) ≤
    (∫ t in Ioi 0, f₁ t) * (∫ t in Ioi 0, p₂ t) +
    (∫ t in Ioi 0, p₂ t) * (∫ t in Ioi 0, f₁ t) at hInt
  rw [hm₁,hm₂] at hInt
  linarith

end

end PersymmetricExtremals.Chains.SineContinuum
