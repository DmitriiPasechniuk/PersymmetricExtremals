import PersymmetricExtremals.Chains.StringMeasure.BridgeHellinger

namespace PersymmetricExtremals.Chains.StringMeasure

open MeasureTheory Real
open scoped ENNReal

noncomputable section

/-- The singular part cancels from the sum of the Hellinger measure and
  twice the geometric-mean measure. -/
theorem bridgeHellinger_add_geometricMean (θ ν : Measure UnitPoint)
    [IsFiniteMeasure θ] [IsFiniteMeasure ν] :
    bridgeHellinger θ ν+(ν.withDensity (fun p => ENNReal.ofReal (2*bridgeRootDensity θ ν p))) = θ+ν := by
  let ρ := bridgeRootDensity θ ν
  let d (p : UnitPoint) := ENNReal.ofReal ((ρ p-1)^2)
  let b (p : UnitPoint) := ENNReal.ofReal (2*ρ p)
  have hd : Measurable d := (((bridgeRootDensity_measurable θ ν).sub measurable_const).pow_const 2).ennreal_ofReal
  have hDensity : (ν.withDensity d)+(ν.withDensity b) = (ν.withDensity (θ.rnDeriv ν))+ν := by
    calc
      _ = ν.withDensity (d+b) := (withDensity_add_left hd b).symm
      _ = ν.withDensity (θ.rnDeriv ν+1) := by
        apply withDensity_congr_ae
        filter_upwards [Measure.rnDeriv_ne_top θ ν] with p hp
        have hρ : 0 ≤ ρ p := sqrt_nonneg _
        have hSum : (ρ p-1)^2+2*ρ p = (θ.rnDeriv ν p).toReal+1 := by
          nlinarith only [bridgeRootDensity_sq θ ν p]
        change ENNReal.ofReal ((ρ p-1)^2)+ENNReal.ofReal (2*ρ p) = θ.rnDeriv ν p+1
        rw [← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg zero_le_two hρ),hSum,
          ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,ENNReal.ofReal_toReal hp,ENNReal.ofReal_one]
      _ = _ := by rw [withDensity_add_left (Measure.measurable_rnDeriv θ ν),withDensity_one]
  rw [bridgeHellinger_decomposition]
  change (ν.withDensity d+θ.singularPart ν)+ν.withDensity b=θ+ν
  calc
    _ = θ.singularPart ν+(ν.withDensity d+ν.withDensity b) := by ac_rfl
    _ = _ := by rw [hDensity,← add_assoc,← θ.haveLebesgueDecomposition_add ν]

/-- Weighted Hellinger identity for any bounded measurable test. -/
theorem bridgeHellinger_bounded_moment (θ ν : Measure UnitPoint)
    [IsFiniteMeasure θ] [IsFiniteMeasure ν] {f : UnitPoint → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ p, ‖f p‖ ≤ C) :
    (∫ p, f p ∂bridgeHellinger θ ν)+2*(∫ p, f p*bridgeRootDensity θ ν p ∂ν) =
      (∫ p, f p ∂θ)+(∫ p, f p ∂ν) := by
  have hI (μ : Measure UnitPoint) [IsFiniteMeasure μ] : Integrable f μ :=
    (integrable_const (μ := μ) C).mono' hf.aestronglyMeasurable
      (ae_of_all _ hC)
  let b (p : UnitPoint) := ENNReal.ofReal (2*bridgeRootDensity θ ν p)
  have hb : Measurable b := ((bridgeRootDensity_measurable θ ν).const_mul 2).ennreal_ofReal
  have h := bridgeHellinger_add_geometricMean θ ν
  change bridgeHellinger θ ν+ν.withDensity b = θ+ν at h
  let _ : IsFiniteMeasure (ν.withDensity b) := isFiniteMeasure_of_le (θ+ν) (by rw [← h]; exact Measure.le_add_left le_rfl)
  have hInt := congrArg (fun μ : Measure UnitPoint => ∫ p, f p ∂μ) h
  rw [integral_add_measure (hI _) (hI _),integral_add_measure (hI _) (hI _)] at hInt
  rw [integral_withDensity_eq_integral_toReal_smul hb (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hInt
  have hPull : (∫ p, (b p).toReal • f p ∂ν) = 2*(∫ p, f p*bridgeRootDensity θ ν p ∂ν) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      change (ENNReal.ofReal (2*bridgeRootDensity θ ν p)).toReal*f p = _
      have hρ : 0 ≤ bridgeRootDensity θ ν p := sqrt_nonneg _
      rw [ENNReal.toReal_ofReal (mul_nonneg zero_le_two hρ)]
      ring
  rwa [hPull] at hInt

end
end PersymmetricExtremals.Chains.StringMeasure
