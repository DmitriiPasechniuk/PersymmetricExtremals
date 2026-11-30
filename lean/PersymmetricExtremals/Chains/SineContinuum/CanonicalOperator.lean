import PersymmetricExtremals.Chains.SineContinuum.CanonicalDensity
import PersymmetricExtremals.Chains.Continuum.UnboundedDiagonal

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum MeasureTheory Real Set
open scoped InnerProductSpace

noncomputable section

/-- The self-adjoint canonical realization diagonalized by the normalized principal modes. -/
def canonicalOperator : LegendreSpace →ₗ.[ℝ] LegendreSpace :=
  unboundedDiagonalOperator sineHilbertBasis mu

theorem canonicalOperator_selfAdjoint : canonicalOperator.adjoint = canonicalOperator :=
  unboundedDiagonalOperator_selfAdjoint _ _

theorem canonicalOperator_basis_mem (j : ℕ) : sineHilbertBasis j ∈ canonicalOperator.domain :=
  unboundedDiagonalDomain_basis _ _ j

theorem canonicalOperator_basis (j : ℕ) :
    canonicalOperator ⟨sineHilbertBasis j, canonicalOperator_basis_mem j⟩ = mu j • sineHilbertBasis j :=
  unboundedDiagonalOperator_basis _ _ j

private theorem inverse_mu_summable : Summable (fun j => |(mu j)⁻¹|) := by
  simpa only [mu_reference, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 1/2)
    (referenceEigenvalue_pos _))] using canonicalReference_sum.summable.mul_left (1/2 : ℝ)

theorem greenOperator_diagonal :
    greenOperator = diagonalOperator sineHilbertBasis (fun j => (mu j)⁻¹) := by
  apply ContinuousLinearMap.ext
  intro f
  have h₁ := greenOperator.hasSum (sineHilbertBasis.hasSum_repr f)
  have h₂ := (diagonalOperator sineHilbertBasis (fun j => (mu j)⁻¹)).hasSum
    (sineHilbertBasis.hasSum_repr f)
  have he : (fun j => greenOperator (sineHilbertBasis.repr f j • sineHilbertBasis j)) =
      (fun j => diagonalOperator sineHilbertBasis (fun j => (mu j)⁻¹)
        (sineHilbertBasis.repr f j • sineHilbertBasis j)) := by
    funext j
    rw [map_smul, map_smul, greenOperator_basis,
      diagonalOperator_basis sineHilbertBasis inverse_mu_summable]
  rw [he] at h₁
  exact h₁.unique h₂

private theorem greenOperator_positive : greenOperator.IsPositive := by
  rw [greenOperator_diagonal]
  exact diagonalOperator_positive _ inverse_mu_summable (fun j => (inv_pos.mpr (mu_positive j)).le)

private theorem greenOperator_repr (f : LegendreSpace) (j : ℕ) :
    sineHilbertBasis.repr (greenOperator f) j = (mu j)⁻¹ * sineHilbertBasis.repr f j := by
  simp only [sineHilbertBasis.repr_apply_apply]
  have h := greenOperator_positive.1 (sineHilbertBasis j) f
  change inner ℝ (greenOperator (sineHilbertBasis j)) f =
    inner ℝ (sineHilbertBasis j) (greenOperator f) at h
  rw [← h, greenOperator_basis, real_inner_smul_left]

theorem greenOperator_mem_canonicalDomain (f : LegendreSpace) :
    greenOperator f ∈ canonicalOperator.domain := by
  refine ⟨f, ?_⟩
  intro j
  rw [greenOperator_repr, ← mul_assoc, mul_inv_cancel₀ (mu_positive j).ne', one_mul]

theorem canonicalOperator_greenOperator (f : LegendreSpace) :
    canonicalOperator ⟨greenOperator f, greenOperator_mem_canonicalDomain f⟩ = f := by
  apply UnboundedDiagonalGraph.unique (unboundedDiagonalOperator_graph sineHilbertBasis mu _)
  intro j
  rw [greenOperator_repr, ← mul_assoc, mul_inv_cancel₀ (mu_positive j).ne', one_mul]

theorem greenOperator_canonicalOperator (f : canonicalOperator.domain) :
    greenOperator (canonicalOperator f) = (f : LegendreSpace) := by
  apply sineHilbertBasis.repr.injective
  ext j
  have h := unboundedDiagonalOperator_graph sineHilbertBasis mu f j
  change sineHilbertBasis.repr (canonicalOperator f) j = mu j * sineHilbertBasis.repr (f : LegendreSpace) j at h
  rw [greenOperator_repr, h, ← mul_assoc, inv_mul_cancel₀ (mu_positive j).ne', one_mul]

theorem twice_greenOperator_basis (j : ℕ) :
    (2 : ℝ) • greenOperator (sineHilbertBasis j) = referenceEigenvalue j • sineHilbertBasis j := by
  rw [greenOperator_basis, smul_smul, mu_reference]
  ring_nf

theorem twice_greenOperator_traceClass : IsTraceClass ((2 : ℝ) • greenOperator) := by
  have h := diagonalOperator_traceBound sineHilbertBasis inverse_mu_summable
  rw [← greenOperator_diagonal] at h
  exact h.smul 2 |>.isTraceClass

end
end PersymmetricExtremals.Chains.SineContinuum
