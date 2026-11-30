import PersymmetricExtremals.Chains.SineContinuum.SpatialCanonicalResolvent

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory StringMeasure

noncomputable section

/-- The quadratic profile in (4.1) for the established representative of `t_p`. -/
def spatialQuadraticProfile (s : UnitPoint) : ℝ :=
  ∫ p : UnitPoint, bridgeWeight p*bridgeDiagonal canonicalBridgeMeasure (1/4) p*
    (spatialCanonicalResidual p s)^2 ∂canonicalBridgeMeasure

/-- `Z=w*S_*^2` with the canonical diagonal of the cut functional. -/
def spatialZ (p : UnitPoint) : ℝ := bridgeWeight p*(bridgeDiagonal canonicalBridgeMeasure (1/4) p)^2

theorem spatialZOne_actual (p : UnitPoint) :
    spatialZOne p = bridgeWeight p*bridgeDiagonal canonicalBridgeMeasure (1/4) p := by
  rw [spatialCanonicalDiagonal]
  change π/4*spatialWeight p*hypergeometricF p*hypergeometricF (1-p) =
    spatialWeight p*(π/4*hypergeometricF p*hypergeometricF (1-p))
  ring

theorem spatialZOne_le_Z (p : UnitPoint) : spatialZOne p ≤ spatialZ p := by
  have h := bridgeDiagonal_ge_one canonicalBridgeMeasure (by norm_num : (0:ℝ)≤1/4) p
  rw [spatialZOne_actual,spatialZ,pow_two]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact le_mul_of_one_le_left (zero_le_one.trans h) h

theorem spatialQuadraticProfile_nonneg (s : UnitPoint) : 0 ≤ spatialQuadraticProfile s := by
  unfold spatialQuadraticProfile
  apply integral_nonneg
  intro p
  have h := zero_lt_one.trans_le
    (bridgeDiagonal_ge_one canonicalBridgeMeasure (by norm_num : (0:ℝ)≤1/4) p)
  have hw := bridgeWeight_pos p.property
  positivity

theorem spatialQuadraticProfile_eq_green (s : UnitPoint) :
    bridgeWeight s^2*spatialQuadraticProfile s =
      ∫ p in Ioo (0:ℝ) 1, spatialZOne p*(deriv (spatialDirichletGreen s) p)^2 := by
  have hw : 0 < spatialWeight s := bridgeWeight_pos s.property
  calc
    _ = spatialWeight s^2 * ∫ p : UnitPoint,
        spatialZOne p*(spatialCanonicalResidual p s)^2 ∂canonicalBridgeMeasure := by
      unfold spatialQuadraticProfile
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        change bridgeWeight p*bridgeDiagonal canonicalBridgeMeasure (1/4) p*(spatialCanonicalResidual p s)^2 =
          spatialZOne p*(spatialCanonicalResidual p s)^2
        rw [spatialZOne_actual]
    _ = ∫ p in Ioo (0:ℝ) 1, spatialWeight s^2*
        (spatialZOne p*(spatialCanonicalResidual p s)^2) := by
      rw [← integral_const_mul,canonicalBridgeMeasure_integral
        (fun p => spatialWeight s^2*(spatialZOne p*(spatialCanonicalResidual p s)^2))]
      rfl
    _ = _ := by
      apply setIntegral_congr_ae measurableSet_Ioo
      have hsNull : ∀ᵐ p ∂(volume : Measure ℝ), p≠(s:ℝ) := by simp [ae_iff]
      filter_upwards [hsNull] with p hne hp
      rw [spatialCanonicalResidual,
        spatialWeightedResidual_eq_negative_Green_derivative hp s.property (Ne.symm hne)]
      field_simp [hw.ne']

end
end PersymmetricExtremals.Chains.SineContinuum
