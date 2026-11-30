import PersymmetricExtremals.Chains.StringMeasure.BridgeHellingerMoments

namespace PersymmetricExtremals.Chains.StringMeasure

open MeasureTheory Real
open scoped ENNReal

noncomputable section

/-- The root densities in the common dominating measure give the same
  weighted affinity as the root density of the absolutely continuous part. -/
theorem bridgeHellinger_cross_moment (θ ν : Measure UnitPoint)
    [IsFiniteMeasure θ] [IsFiniteMeasure ν] {f : UnitPoint → ℝ}
    (hf : Measurable f) {K : ℝ} (hK : ∀ p, ‖f p‖≤K) :
    let μ := θ+ν
    (∫ p, f p*bridgeRootDensity θ μ p*bridgeRootDensity ν μ p ∂μ)=
      ∫ p, f p*bridgeRootDensity θ ν p ∂ν := by
  intro μ
  let r := bridgeRootDensity θ μ
  let s := bridgeRootDensity ν μ
  let b (p : UnitPoint) := ENNReal.ofReal (2*r p*s p)
  let d (p : UnitPoint) := ENNReal.ofReal ((r p-s p)^2)
  have hr : Measurable r := bridgeRootDensity_measurable θ μ
  have hs : Measurable s := bridgeRootDensity_measurable ν μ
  have hd : Measurable d := ((hr.sub hs).pow_const 2).ennreal_ofReal
  have hb : Measurable b := ((hr.const_mul 2).mul hs).ennreal_ofReal
  have hθ : θ≤μ := Measure.le_add_right le_rfl
  have hν : ν≤μ := Measure.le_add_left le_rfl
  have hMeas : bridgeHellinger θ ν+μ.withDensity b=θ+ν := by
    change μ.withDensity d+μ.withDensity b=θ+ν
    calc
      _ = μ.withDensity (d+b) := (withDensity_add_left hd b).symm
      _ = μ.withDensity (θ.rnDeriv μ+ν.rnDeriv μ) := by
        apply withDensity_congr_ae
        filter_upwards [Measure.rnDeriv_ne_top θ μ,Measure.rnDeriv_ne_top ν μ] with p hR hS
        have h₁ : 0≤r p := sqrt_nonneg _
        have h₂ : 0≤s p := sqrt_nonneg _
        have hSum : (r p-s p)^2+2*r p*s p=(θ.rnDeriv μ p).toReal+(ν.rnDeriv μ p).toReal := by
          nlinarith only [bridgeRootDensity_sq θ μ p,bridgeRootDensity_sq ν μ p]
        change ENNReal.ofReal ((r p-s p)^2)+ENNReal.ofReal (2*r p*s p)=θ.rnDeriv μ p+ν.rnDeriv μ p
        rw [← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two h₁) h₂),hSum,
          ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hR,
          ENNReal.ofReal_toReal hS]
      _ = _ := by rw [withDensity_add_left (Measure.measurable_rnDeriv θ μ),
        Measure.withDensity_rnDeriv_eq θ μ hθ.absolutelyContinuous,
        Measure.withDensity_rnDeriv_eq ν μ hν.absolutelyContinuous]
  let _ : IsFiniteMeasure (μ.withDensity b) := isFiniteMeasure_of_le (θ+ν)
    (by rw [← hMeas]; exact Measure.le_add_left le_rfl)
  have hI (κ : Measure UnitPoint) [IsFiniteMeasure κ] : Integrable f κ :=
    (integrable_const (μ := κ) K).mono' hf.aestronglyMeasurable (ae_of_all _ hK)
  have hInt := congrArg (fun κ : Measure UnitPoint => ∫ p, f p ∂κ) hMeas
  rw [integral_add_measure (hI _) (hI _),integral_add_measure (hI _) (hI _),
    integral_withDensity_eq_integral_toReal_smul hb (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hInt
  have hPull : (∫ p, (b p).toReal • f p ∂μ)=2*(∫ p, f p*r p*s p ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      have h₁ : 0≤r p := sqrt_nonneg _
      have h₂ : 0≤s p := sqrt_nonneg _
      change (ENNReal.ofReal (2*r p*s p)).toReal*f p=2*(f p*r p*s p)
      rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg zero_le_two h₁) h₂)]
      ring
  rw [hPull] at hInt
  linarith only [hInt,bridgeHellinger_bounded_moment θ ν hf hK]

end
end PersymmetricExtremals.Chains.StringMeasure
