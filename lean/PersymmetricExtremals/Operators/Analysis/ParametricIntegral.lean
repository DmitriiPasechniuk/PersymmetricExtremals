import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.Order.Compact

/-! Differentiation under a finite interval integral from continuous derivatives on a rectangle.
Source: mathlib, Mathlib.Analysis.Calculus.ParametricIntervalIntegral,
Mathlib.Topology.Order.Compact — differentiation under a compact parameter integral. The needed form
is proved here.
-/
namespace PersymmetricExtremals.Operators.Analysis
noncomputable section
open Set Filter MeasureTheory Topology

/-- Differentiation under a finite interval integral from continuous derivatives on a rectangle.
The compact rectangle supplies the uniform dominator, so applications need no separate
measure-theoretic hypotheses.

The derivative `HasDerivAt (fun u => ∫ t in a..b, F u t) (∫ t in
a..b, F' x t) x`.

Source: mathlib, Mathlib.Analysis.Calculus.ParametricIntervalIntegral,
Mathlib.Topology.Order.Compact — differentiation under a compact parameter integral.
-/
theorem hasDerivAt_integral_rectangle
    (F F' : ℝ → ℝ → ℝ) {lo hi a b x : ℝ} (hx : x ∈ Ioo lo hi) (hab : a ≤ b)
    (hF : ∀ u ∈ Icc lo hi, ContinuousOn (F u) (Icc a b))
    (hF' : ContinuousOn F'.uncurry (Icc lo hi ×ˢ Icc a b))
    (hder : ∀ u ∈ Icc lo hi, ∀ t ∈ Icc a b, HasDerivAt (fun u => F u t) (F' u t) u) :
    HasDerivAt (fun u => ∫ t in a..b, F u t) (∫ t in a..b, F' x t) x := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := lo) (b := hi)).prod
    (isCompact_Icc (a := a) (b := b))).bddAbove_image hF'.norm
  have hmem : Icc lo hi ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hxc : x ∈ Icc lo hi := ⟨hx.1.le, hx.2.le⟩
  have hF'x : ContinuousOn (F' x) (Icc a b) := by
    exact hF'.comp (continuousOn_const.prodMk continuousOn_id)
      (by intro t ht; exact ⟨hxc, ht⟩)
  have hFxint := (hF x hxc).intervalIntegrable_of_Icc (μ := volume) hab
  have hF'xint := hF'x.intervalIntegrable_of_Icc (μ := volume) hab
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := Icc lo hi) (bound := fun _ => M) (μ := volume)
    hmem ?_ hFxint hF'xint.def'.aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hmem] with u hu
    exact ((hF u hu).intervalIntegrable_of_Icc (μ := volume) hab).def'.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t ht u hu
    have ht' : t ∈ Icc a b := by
      rw [uIoc_of_le hab] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact hM (mem_image_of_mem (fun p : ℝ × ℝ => ‖F'.uncurry p‖)
      (show (u,t) ∈ Icc lo hi ×ˢ Icc a b from ⟨hu, ht'⟩))
  · apply Filter.Eventually.of_forall
    intro t ht u hu
    have ht' : t ∈ Icc a b := by
      rw [uIoc_of_le hab] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact hder u hu t ht'

end
end PersymmetricExtremals.Operators.Analysis
