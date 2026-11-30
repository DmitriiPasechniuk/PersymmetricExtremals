import PersymmetricExtremals.Chains.SineContinuum.RealLineCoordinate
import Mathlib.Topology.Order.ExtendFrom

/-! The continuous kernel on the full closed square.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The identity `l 0=0`. -/
theorem l_zero : l 0=0 := by simp [l,PersymmetricExtremals.Operators.SineJacobi.sineProfile]
/-- The identity `l 1=0`. -/
theorem l_one : l 1=0 := by simp [l,PersymmetricExtremals.Operators.SineJacobi.sineProfile]
/-- The identity `r 0=0`. -/
theorem r_zero : r 0=0 := by simpa only [r,sub_zero] using l_one
/-- The identity `r 1=0`. -/
theorem r_one : r 1=0 := by simpa only [r,sub_self] using l_zero

/-- Continuity on a set: `ContinuousOn f (Icc (0:ℝ) 1)`. -/
private theorem continuousOn_closed_interval {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo (0:ℝ) 1)) (h0 : f 0=0) (h1 : f 1=0)
    (hl : Filter.Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0))
    (hr : Filter.Tendsto f (𝓝[<] (1:ℝ)) (𝓝 0)) : ContinuousOn f (Icc (0:ℝ) 1) := by
  apply (continuousOn_Icc_extendFrom_Ioo hf hl hr).congr
  intro x hx
  have hxcl : x ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]; exact hx
  symm
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hi
  · rw [h0]
    exact extendFrom_eq hxcl (hl.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self))
  · rw [h1]
    exact extendFrom_eq hxcl (hr.mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self))
  · exact extendFrom_extends hf x hi

/-- Continuity on a set: `ContinuousOn l (Icc (0:ℝ) 1)`. -/
theorem l_continuousOn : ContinuousOn l (Icc (0:ℝ) 1) :=
  continuousOn_closed_interval (fun _ ht => (l_derivative ht).continuousAt.continuousWithinAt)
    l_zero l_one l_left_limit l_right_limit

/-- Continuity on a set: `ContinuousOn r (Icc (0:ℝ) 1)`. -/
theorem r_continuousOn : ContinuousOn r (Icc (0:ℝ) 1) :=
  continuousOn_closed_interval (fun _ ht => (r_derivative ht).continuousAt.continuousWithinAt)
    r_zero r_one r_left_limit r_right_limit

/-- The kernel is continuous on the full closed square.

Continuity on a set: `ContinuousOn (fun z : ℝ × ℝ => green z.1 z.2) (Icc (0:ℝ) 1 ×ˢ
Icc (0:ℝ) 1)`.
-/
theorem green_continuousOn :
    ContinuousOn (fun z : ℝ × ℝ => green z.1 z.2) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
  have hl : ContinuousOn (fun z : ℝ × ℝ => l (min z.1 z.2))
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := l_continuousOn.comp (continuous_fst.min continuous_snd).continuousOn
    (fun _ hz => ⟨le_min hz.1.1 hz.2.1,(min_le_left _ _).trans hz.1.2⟩)
  have hr : ContinuousOn (fun z : ℝ × ℝ => r (max z.1 z.2))
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := r_continuousOn.comp (continuous_fst.max continuous_snd).continuousOn
    (fun _ hz => ⟨hz.1.1.trans (le_max_left _ _),max_le hz.1.2 hz.2.2⟩)
  exact (hl.const_mul (1/2:ℝ)).mul hr

/-- Continuity on a set: `ContinuousOn SineJacobi.phi (Icc (0:ℝ) 1)`. -/
theorem phi_continuousOn : ContinuousOn SineJacobi.phi (Icc (0:ℝ) 1) := by
  have he : SineJacobi.phi=l*r := by funext t; exact phi_product t
  rw [he]
  exact l_continuousOn.mul r_continuousOn

end
end PersymmetricExtremals.Chains.SineContinuum
