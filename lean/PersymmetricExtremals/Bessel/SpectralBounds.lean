import PersymmetricExtremals.Jacobi.PaddedSpectrum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! The Bessel edge spectrum is summable. Passing the
finite Jacobi second traces through a summable inverse-square bound proves
the full second Rayleigh sum. The first sum is only bounded here; its
equality is a separate no-loss-of-mass argument.
Source: ordered Jacobi limits, bounded positive traces and the dominated convergence theorem for series.
-/
namespace PersymmetricExtremals.Bessel
noncomputable section
open Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- Every initial sum of the Bessel edge spectrum is bounded by the mass expression.
-/
theorem edgeValue_partial_sum_le {a : ℝ} (ha : -1<a) (K : ℕ) :
    (∑ k∈Finset.range K,edgeValue a ha k)≤1/(2*(a+1)) := by
  have hb : (-1:ℝ)<0 := by norm_num
  have hp := tendsto_finsetSum (Finset.range K) (fun k _ => PersymmetricExtremals.Jacobi.finiteLambdaAt_tendsto ha hb k)
  have hm := PersymmetricExtremals.Jacobi.finiteLambda_sum_tendsto ha hb
  apply le_of_tendsto_of_tendsto hp hm
  exact Eventually.of_forall fun n => by
    change (∑ k∈Finset.range K,PersymmetricExtremals.Jacobi.finiteLambdaAt a 0 ha hb n k)≤
      ∑ i:Fin n,PersymmetricExtremals.Jacobi.finiteLambda a 0 ha hb n i
    have he := PersymmetricExtremals.Jacobi.finiteLambdaAt_tsum ha hb n id rfl
    simp only [id_eq] at he
    rw [← he]
    exact (PersymmetricExtremals.Jacobi.finiteLambdaAt_summable ha hb n).sum_le_tsum (Finset.range K)
      (fun k _ => PersymmetricExtremals.Jacobi.finiteLambdaAt_nonneg ha hb n k)

/-- The infinite Bessel edge spectrum is summable.
-/
theorem edgeValue_summable {a : ℝ} (ha : -1<a) : Summable (edgeValue a ha) :=
  summable_of_sum_range_le (fun k => (edgeValue_properties ha).1 k |>.le) (edgeValue_partial_sum_le ha)

/-- The inverse-square integer majorant with any fixed scalar numerator is summable.
-/
theorem inverse_square_majorant_summable (C : ℝ) : Summable (fun k : ℕ => C^2/(k+1:ℝ)^2) := by
  have h : Summable (fun k : ℕ => 1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hs := h.comp_injective Nat.succ_injective
  have hm := hs.mul_left (C^2)
  simpa only [Function.comp_def,Nat.cast_succ,mul_one_div] using hm

end
end PersymmetricExtremals.Bessel
