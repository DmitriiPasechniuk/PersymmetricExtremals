import PersymmetricExtremals.Chains.Continuum.NuclearSeries
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A finite orthonormal basis gives a finite nuclear bound for every operator.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open scoped InnerProductSpace BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite orthonormal basis gives a finite nuclear bound for every operator:
`TraceBound T (∑ i, ‖T (b i)‖)`.
-/
theorem finite_basis_traceBound {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) :
    TraceBound T (∑ i, ‖T (b i)‖) := by
  have he : T = ∑ i, InnerProductSpace.rankOne ℝ (T (b i)) (b i) := by
    apply ContinuousLinearMap.ext
    intro u
    conv_lhs => rw [← b.sum_repr u]
    rw [map_sum]
    simp only [map_smul,sum_apply,InnerProductSpace.rankOne_apply,OrthonormalBasis.repr_apply_apply]
  have h := traceBound_tsum (Summable.of_finite (f := fun i => InnerProductSpace.rankOne ℝ (T (b i)) (b i)))
    (Summable.of_finite (f := fun i => ‖T (b i)‖)) (fun i => by
      simpa only [b.orthonormal.norm_eq_one,mul_one] using traceBound_rankOne (T (b i)) (b i))
  simpa only [tsum_fintype,← he] using h

/-- The trace-class property: `IsTraceClass T`. -/
theorem euclidean_isTraceClass {ι : Type*} [Fintype ι]
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : IsTraceClass T :=
  (finite_basis_traceBound (EuclideanSpace.basisFun ι ℝ) T).isTraceClass

end
end PersymmetricExtremals.Chains.Continuum
