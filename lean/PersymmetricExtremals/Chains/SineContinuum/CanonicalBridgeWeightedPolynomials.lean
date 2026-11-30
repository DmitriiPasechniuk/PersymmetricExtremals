import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeLegendreNorm
import PersymmetricExtremals.Chains.SineContinuum.LegendreHilbertBasis

namespace PersymmetricExtremals.Chains.SineContinuum

open Polynomial MeasureTheory Set
open scoped ENNReal Interval

noncomputable section

attribute [local instance] Measure.Subtype.measureSpace

abbrev LegendreSymmetricInterval := Icc (-1 : ℝ) 1

/-- Lebesgue measure with the classical derivative-mode weight `1 - z²`. -/
def legendreDerivativeMeasure : Measure LegendreSymmetricInterval :=
  (volume : Measure LegendreSymmetricInterval).withDensity
    (fun z => ENNReal.ofReal (1-(z:ℝ)^2))

instance legendreDerivativeMeasure_finite : IsFiniteMeasure legendreDerivativeMeasure := by
  have hVolume : (volume : Measure LegendreSymmetricInterval) univ < ∞ := by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  unfold legendreDerivativeMeasure
  apply isFiniteMeasure_withDensity (lt_top_iff_ne_top.1 _)
  calc
    (∫⁻ z : LegendreSymmetricInterval, ENNReal.ofReal (1-(z:ℝ)^2)) ≤ ∫⁻ _z : LegendreSymmetricInterval, 1 :=
      lintegral_mono (fun z => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (sub_le_self _ (sq_nonneg (z:ℝ))))
    _ < ∞ := by simpa using hVolume

/-- Real polynomials have dense range in the exact weighted `L²` of §3.4. -/
theorem legendreDerivativeMeasure_polynomials_dense :
    DenseRange (fun q : Polynomial ℝ =>
      ContinuousMap.toLp 2 legendreDerivativeMeasure ℝ (q.toContinuousMapOn LegendreSymmetricInterval)) := by
  have hp : DenseRange (Polynomial.toContinuousMapOnAlgHom LegendreSymmetricInterval) := by
    rw [denseRange_iff_closure_range, ← polynomialFunctions_coe,
      ← Subalgebra.topologicalClosure_coe, polynomialFunctions.topologicalClosure]
    rfl
  exact (ContinuousMap.toLp_denseRange ℝ legendreDerivativeMeasure (p := 2) ℝ (by norm_num)).comp hp
    (ContinuousMap.toLp 2 legendreDerivativeMeasure ℝ).continuous

/-- The printed normalization on `[-1, 1]`, obtained by an affine change of variable. -/
theorem legendre_weighted_derivative_norm (j : ℕ) :
    (∫ z in (-1:ℝ)..1, (1-z^2)*(deriv (legendre j) z)^2) =
      2*(j:ℝ)*(j+1)/(2*(j:ℝ)+1) := by
  let f (z : ℝ) := (1-z^2)*(deriv (legendre j) z)^2
  have hSub := intervalIntegral.integral_comp_mul_add (a := (0:ℝ)) (b := (1:ℝ))
    (c := (-2:ℝ)) f (by norm_num) 1
  norm_num only [mul_zero,zero_add,mul_one,show (-2:ℝ)+1 = -1 by norm_num] at hSub
  rw [intervalIntegral.integral_symm (a := (-1:ℝ)) (b := 1)] at hSub
  simp only [smul_eq_mul] at hSub
  have hF (p : ℝ) : f (-2*p+1) = p*(1-p)*((shifted j).derivative.eval p)^2 := by
    unfold f
    rw [(legendre_derivative j _).deriv]
    unfold legendre₁
    rw [show (1-(-2*p+1))/2 = p by ring]
    ring
  simp_rw [hF] at hSub
  rw [shiftedLegendre_weighted_derivative_norm] at hSub
  change (∫ z in (-1:ℝ)..1, f z) = _
  unfold canonicalBridgeDegree at hSub
  rw [show 2*(j:ℝ)*(j+1)/(2*(j:ℝ)+1) = 2*((j:ℝ)*(j+1)/(2*(j:ℝ)+1)) by ring]
  linarith only [hSub]

end
end PersymmetricExtremals.Chains.SineContinuum
