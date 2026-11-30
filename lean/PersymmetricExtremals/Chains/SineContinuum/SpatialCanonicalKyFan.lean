import PersymmetricExtremals.Chains.Continuum.SpectralKyFan
import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeCovarianceBasis
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Trace

namespace PersymmetricExtremals.Chains.SineContinuum

open Set MeasureTheory StringMeasure Continuum
open scoped InnerProductSpace
noncomputable section

private def canonicalPrefixModes (N : ℕ) (i : Fin N) : bridgeSpace :=
  canonicalBridgeCovarianceMode (i.val+1)

/-- The orthogonal projection onto the first `N` positive canonical covariance modes. -/
def canonicalBridgePrefixProjection (N : ℕ) : bridgeSpace →L[ℝ] bridgeSpace :=
  let S := Submodule.span ℝ (range (canonicalPrefixModes N))
  letI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range _)
  S.starProjection

/-- The finite matrix of the compressed covariance in those orthonormal modes. -/
def canonicalBridgePrefixCompression (θ : Measure UnitPoint) [IsProbabilityMeasure θ] (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => inner ℝ (canonicalPrefixModes N i)
    (canonicalBridgePrefixProjection N
      (bridgeCovariance θ (canonicalBridgePrefixProjection N (canonicalPrefixModes N j))))

theorem canonicalBridge_prefix_quadratic_le (θ : Measure UnitPoint) [IsProbabilityMeasure θ]
    (N : ℕ) :
    (∑ i ∈ Finset.range N, inner ℝ (canonicalBridgeCovarianceMode (i+1))
      (bridgeCovariance θ (canonicalBridgeCovarianceMode (i+1)))) ≤
    ∑ i ∈ Finset.range N, (bridgeCovarianceData θ).eigenvalue i := by
  have hu : Orthonormal ℝ (canonicalPrefixModes N) :=
    canonicalBridgeCovarianceMode_orthonormal.comp Fin.val Fin.val_injective
  have h := (bridgeCovarianceData θ).orthonormal_sum_quadratic_le (canonicalPrefixModes N) hu
  let q (i : ℕ) := inner ℝ (canonicalBridgeCovarianceMode (i+1))
    (bridgeCovariance θ (canonicalBridgeCovarianceMode (i+1)))
  change (∑ i : Fin N, q i.val) ≤ _ at h
  exact (Fin.sum_univ_eq_sum_range q N) ▸ h

theorem canonicalBridge_prefix_compression_trace (θ : Measure UnitPoint) [IsProbabilityMeasure θ]
    (N : ℕ) :
    Matrix.trace (canonicalBridgePrefixCompression θ N) =
      ∑ i ∈ Finset.range N, inner ℝ (canonicalBridgeCovarianceMode (i+1))
        (bridgeCovariance θ (canonicalBridgeCovarianceMode (i+1))) := by
  let u := canonicalPrefixModes N
  let S := Submodule.span ℝ (range u)
  let hFin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range _)
  have hU (i : Fin N) : u i ∈ S := Submodule.subset_span (mem_range_self i)
  have hP (i : Fin N) : S.starProjection (u i) = u i :=
    S.starProjection_eq_self_iff.2 (hU i)
  rw [Matrix.trace, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (u i) (S.starProjection (bridgeCovariance θ (S.starProjection (u i)))) =
    inner ℝ (u i) (bridgeCovariance θ (u i))
  rw [hP i,← S.inner_starProjection_left_eq_right,hP i]

end
end PersymmetricExtremals.Chains.SineContinuum
