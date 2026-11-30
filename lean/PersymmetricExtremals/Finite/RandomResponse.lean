import PersymmetricExtremals.Finite.Recurrence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L2Space

namespace PersymmetricExtremals

open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem response_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {β : ℝ} (hβ : -1 < β) {n : ℕ} (J : closedFiber β hβ n)
    (A : Fin n → Ω → ℝ) (hA : ∀ i, MemLp (A i) 2 μ)
    (hind : ∀ i j, i ≠ j → IndepFun (A i) (A j) μ)
    (hvar : ∀ i, variance (A i) μ = 1) :
    variance (fun x => ∑ i, J.val.green i i * A i x) μ = J.val.energy := by
  let B (i : Fin n) (x : Ω) := J.val.green i i * A i x
  have hB (i : Fin n) : MemLp (B i) 2 μ := (hA i).const_mul _
  have hBi (i j : Fin n) (hij : i ≠ j) : IndepFun (B i) (B j) μ :=
    (hind i j hij).comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hs := IndepFun.variance_sum (s := Finset.univ)
    (fun i _ => hB i) (fun i _ j _ hij => hBi i j hij)
  simp only [show (fun x => ∑ i, J.val.green i i * A i x) = ∑ i, B i by
    ext x; simp [B, Finset.sum_apply], hs]
  simp [B, variance_const_mul, hvar, Chains.Jacobi.energy]

end PersymmetricExtremals
