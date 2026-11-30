import PersymmetricExtremals.Chains.StringMeasure.StringBridgePositiveSpectrum
import PersymmetricExtremals.Chains.Continuum.SpectralQuadratic
import Mathlib.Analysis.InnerProductSpace.Rayleigh

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum MeasureTheory
open scoped InnerProductSpace

noncomputable section

private theorem positiveSpectralData_norm_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E}
    (D : PositiveSpectralData T) (hT : T.IsPositive) :
    ‖T‖ = D.eigenvalue 0 := by
  classical
  apply le_antisymm
  · rw [T.norm_eq_iSup_rayleighQuotient hT.isSymmetric]
    apply ciSup_le
    intro x
    have hQ := D.quadratic_le_eigenvalue 0 x (by simp [spectralSelected])
    have hN : 0 ≤ ⟪x,T x⟫_ℝ := hT.re_inner_nonneg_right x
    change |⟪T x,x⟫_ℝ / ‖x‖^2| ≤ D.eigenvalue 0
    rw [real_inner_comm x (T x),abs_of_nonneg (div_nonneg hN (sq_nonneg _))]
    by_cases hx : x = 0
    · subst x
      simp only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),div_zero]
      exact D.eigenvalue_nonneg 0
    · exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.2 hx))).2 hQ
  · cases h : spectralNext D.summable (spectralSelected D.summable 0) with
    | none =>
      change spectralSorted D.summable 0 ≤ ‖T‖
      simpa only [spectralSorted,h,Option.elim_none] using norm_nonneg T
    | some i =>
      change spectralSorted D.summable 0 ≤ ‖T‖
      rw [spectralSorted_eq D.summable h]
      have H := T.le_opNorm (D.basis i)
      simp only [D.equation,norm_smul,D.basis.orthonormal.norm_eq_one,
        Real.norm_of_nonneg (D.nonneg i),mul_one] at H
      exact H

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

/-- The first sorted integral-operator eigenvalue equals its operator norm. -/
theorem bridgeIntegralOperator_norm_top :
    ‖bridgeIntegralOperator θ‖ = (bridgeIntegralData θ).eigenvalue 0 :=
  positiveSpectralData_norm_top (bridgeIntegralData θ) (bridgeIntegralOperator_positive θ)

/-- The sampling operator norm is the square root of the first sorted level. -/
theorem bridgeSampling_norm_top :
    ‖bridgeSampling θ‖ = Real.sqrt ((bridgeIntegralData θ).eigenvalue 0) := by
  have h := ContinuousLinearMap.norm_adjoint_comp_self (bridgeSampling θ).adjoint
  rw [ContinuousLinearMap.adjoint_adjoint,LinearIsometryEquiv.norm_map,← pow_two,
    ← bridgeIntegralOperator,bridgeIntegralOperator_norm_top] at h
  rw [h,Real.sqrt_sq (norm_nonneg _)]

end
end PersymmetricExtremals.Chains.StringMeasure
