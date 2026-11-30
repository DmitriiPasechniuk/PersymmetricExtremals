import PersymmetricExtremals.Chains.SineContinuum.SpatialCanonicalResolvent
import PersymmetricExtremals.Chains.SineContinuum.ThetaEndpointDecay

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory StringMeasure
open scoped Interval

noncomputable section

theorem canonicalBridgeDensity_ae :
    ∀ᵐ p : UnitPoint ∂canonicalBridgeMeasure,
      ((canonicalBridgeMeasure.map Subtype.val).rnDeriv volume) p = 1 := by
  have h : ∀ᵐ p ∂unitMeasure, unitMeasure.rnDeriv volume p = 1 := by
    have h := Measure.rnDeriv_restrict_self (volume : Measure ℝ) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
    filter_upwards [ae_restrict_of_ae h,ae_restrict_mem (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
      with p he hp
    exact he.trans (indicator_of_mem hp _)
  rw [← canonicalBridgeMeasure_map] at h
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp h

/-- The energy in (3.9), expressed directly using the functional of (3.3). -/
theorem spatialCanonicalEnergy_integral :
    measureEnergy canonicalBridgeMeasure (1/4) = ENNReal.ofReal ((π^2/16)*
      ∫ p in (0:ℝ)..1, spatialWeight p*hypergeometricF p^2*hypergeometricF (1-p)^2) := by
  let g (p : ℝ) := spatialWeight p*hypergeometricF p^2*hypergeometricF (1-p)^2
  let G (p : ℝ) := (π^2/16)*g p
  have hG : IntegrableOn G (Ioo 0 1) volume := by
    have hg := cSin_integrand_integrable_of_theta thetaEnergy_integrable
    change IntervalIntegrable g volume 0 1 at hg
    have hg' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg
    exact (hg'.mono_set Ioo_subset_Ioc_self).const_mul _
  have hpos : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] G :=
    ae_of_all _ fun p => by dsimp [G,g,spatialWeight]; positivity
  change measureEnergy canonicalBridgeMeasure (1/4) = ENNReal.ofReal ((π^2/16)*∫ p in (0:ℝ)..1, g p)
  calc
    _ = ∫⁻ p : UnitPoint, ENNReal.ofReal (G p) ∂canonicalBridgeMeasure := by
      unfold measureEnergy
      apply lintegral_congr_ae
      filter_upwards [canonicalBridgeDensity_ae] with p hp
      rw [hp,ENNReal.toReal_one,sqrt_one,ENNReal.ofReal_one,div_one,spatialCanonicalDiagonal]
      congr 1
      change spatialWeight p*((π/4)*hypergeometricF p*hypergeometricF (1-p))^2 = G p
      dsimp only [G,g]
      ring
    _ = ∫⁻ p in Ioo (0:ℝ) 1, ENNReal.ofReal (G p) :=
      lintegral_subtype_comap (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo
        (fun p => ENNReal.ofReal (G p))
    _ = ENNReal.ofReal (∫ p in Ioo (0:ℝ) 1, G p) :=
      (ofReal_integral_eq_lintegral_ofReal hG hpos).symm
    _ = _ := by
      simp only [G,integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]

theorem spatialCanonicalEnergy_cSin :
    measureEnergy canonicalBridgeMeasure (1/4) = ENNReal.ofReal (π^3/64*cSin) := by
  rw [spatialCanonicalEnergy_integral,cSin]
  simp only [spatialWeight]
  congr 1
  rw [← mul_assoc]
  congr 1
  field_simp [pi_ne_zero]
  norm_num

end
end PersymmetricExtremals.Chains.SineContinuum
