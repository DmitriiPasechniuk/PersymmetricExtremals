import PersymmetricExtremals.Finite.ReversalWeights
import PersymmetricExtremals.Finite.AnalyticGram
import Mathlib.Analysis.Analytic.Constructions

/-! The logarithmic inverse chart is defined on the full real coordinate space.
Common additive shifts are redundant; the inverse and shift identities
express the quotient by constants.
Source: elementary exponential/logarithm calculus and the finite spectral chart.
-/
namespace PersymmetricExtremals.Finite
noncomputable section
open PersymmetricExtremals.Operators PersymmetricExtremals.Chains Real InnerProductSpace
open scoped BigOperators InnerProductSpace
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (S : Nodes (n+1))

/-- The partition sum in logarithmic spectral coordinates.
-/
def logNormalizer (ell : Fin (n+1) → ℝ) : ℝ :=
  ∑ k, Real.exp (ell k) * |S.polynomial.derivative.eval (S.value k)|⁻¹

/-- The logarithmic partition sum never vanishes.
-/
theorem logNormalizer_pos (ell : Fin (n+1) → ℝ) : 0 < logNormalizer S ell := by
  apply Finset.sum_pos
  · intro k _
    exact mul_pos (Real.exp_pos _) (inv_pos.mpr (abs_pos.mpr (S.derivative_ne_zero k)))
  · exact Finset.univ_nonempty

/-- The probability vector represented by logarithmic coordinates.
-/
def logWeights (ell : Fin (n+1) → ℝ) : WeightSimplex (n+1) := by
  refine ⟨fun k => Real.exp (ell k) * |S.polynomial.derivative.eval (S.value k)|⁻¹ /
    logNormalizer S ell, ?_, ?_⟩
  · intro k
    exact div_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr
      (abs_pos.mpr (S.derivative_ne_zero k)))) (logNormalizer_pos S ell)
  · rw [← Finset.sum_div]
    exact div_self (logNormalizer_pos S ell).ne'

/-- Zero logarithmic coordinates represent the canonical persymmetric weights.
-/
theorem logWeights_zero : logWeights S 0 = S.persymmetricWeights := by
  apply Subtype.ext
  funext k
  simp [logWeights, logNormalizer, Nodes.persymmetricWeights, Nodes.derivativeNormalizer]

/-- The fibre element in logarithmic spectral coordinates.
-/
def logFiber (ell : Fin (n+1) → ℝ) : Fiber (n+1) S.polynomial :=
  reconstructFiber S (logWeights S ell)

/-- Each coordinate of the open-simplex probability vector is globally real-analytic.
-/
theorem logWeights_analytic (ell : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    AnalyticAt ℝ (fun v => (logWeights S v).val k) ell := by
  -- Coordinate projections are continuous linear maps; the normalization denominator is positive everywhere.
  have he (j : Fin (n+1)) : AnalyticAt ℝ
      (fun v : Fin (n+1) → ℝ => Real.exp (v j) *
        |S.polynomial.derivative.eval (S.value j)|⁻¹) ell :=
    by
      have hj : AnalyticAt ℝ (fun v : Fin (n+1) → ℝ => v j) ell :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) j).analyticAt ell
      exact ((AnalyticGram.exp_analytic (ell j)).comp (f := fun v : Fin (n+1) → ℝ => v j) hj).mul
        analyticAt_const
  have hz : AnalyticAt ℝ (logNormalizer S) ell :=
    Finset.analyticAt_fun_sum _ (fun j _ => he j)
  exact (he k).div hz (logNormalizer_pos S ell).ne'

end
end PersymmetricExtremals.Finite
