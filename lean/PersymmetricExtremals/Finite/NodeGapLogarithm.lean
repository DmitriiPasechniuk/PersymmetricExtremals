import PersymmetricExtremals.Finite.NodeWeightRatios
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace PersymmetricExtremals.Finite

open Real
noncomputable section

variable {n : ℕ}

theorem abs_log_div_le_abs_sub_div_min {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    |log (x/y)|≤|x-y| / min x y := by
  rcases le_total x y with h | h
  · have hxy : log (x/y) ≤ 0 := log_nonpos (div_nonneg hx.le hy.le) ((div_le_one hy).mpr h)
    rw [abs_of_nonpos hxy,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub,
      log_div hx.ne' hy.ne',neg_sub,← log_div hy.ne' hx.ne']
    exact (log_le_sub_one_of_pos (div_pos hy hx)).trans_eq (by rw [sub_div,div_self hx.ne'])
  · have hxy : 0 ≤ log (x/y) := log_nonneg ((one_le_div hy).mpr h)
    rw [abs_of_nonneg hxy,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (log_le_sub_one_of_pos (div_pos hx hy)).trans_eq (by rw [sub_div,div_self hy.ne'])

theorem Nodes.absoluteGap_pos (S : Nodes (n+1)) {i j : Fin (n+1)} (h : i≠j) :
    0 < |S.value i-S.value j| :=
  abs_pos.mpr (sub_ne_zero.mpr (fun he => h (S.strictAnti.injective he)))

theorem Nodes.gap_log_ratio_pointwise (S₀ S : Nodes (n+1)) {i j : Fin (n+1)} (h : i≠j) :
    let p := |S₀.value i-S₀.value j|
    let q := |S.value i-S.value j|
    |log (p/q)|≤(|S.value i-S₀.value i|+|S.value j-S₀.value j|)/min p q := by
  dsimp only
  let p := |S₀.value i-S₀.value j|
  let q := |S.value i-S.value j|
  have hp : 0<p := S₀.absoluteGap_pos h
  have hq : 0<q := S.absoluteGap_pos h
  refine (abs_log_div_le_abs_sub_div_min hp hq).trans ?_
  apply div_le_div_of_nonneg_right _ (le_min hp.le hq.le)
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show (S₀.value i-S₀.value j)-(S.value i-S.value j) =
    (S.value j-S₀.value j)-(S.value i-S₀.value i) by ring]
  exact (abs_sub _ _).trans_eq (add_comm _ _)

theorem Nodes.gapRatio_log_eq_sum (S₀ S : Nodes (n+1)) (i : Fin (n+1)) :
    log (S₀.gapRatio S i) = ∑ j ∈ Finset.univ.erase i,
      log (|S₀.value i-S₀.value j| / |S.value i-S.value j|) := by
  unfold Nodes.gapRatio
  apply log_prod
  intro j hj
  have h := (Finset.mem_erase.mp hj).1.symm
  exact (div_pos (S₀.absoluteGap_pos h) (S.absoluteGap_pos h)).ne'

end
end PersymmetricExtremals.Finite
