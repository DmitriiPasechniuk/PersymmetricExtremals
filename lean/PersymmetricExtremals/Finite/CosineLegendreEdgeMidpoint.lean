import PersymmetricExtremals.Finite.CosineLegendreEdgeBounds
import PersymmetricExtremals.Finite.CosineLegendreFlow
import PersymmetricExtremals.Chains.SineContinuum.LegendreFormSmoothness
import PersymmetricExtremals.Chains.SineContinuum.MidpointQuadrature

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory Filter
open Chains.SineContinuum.LegendreForm
open scoped Topology
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem legendreEdgeBranch_contDiffAt (hβ : -1 < β) (i : Fin (n+1))
    (m : Fin n) {s : ℝ} (hs : s ∈ legendreEdgeCell β n m) :
    ContDiffAt ℝ 3 (legendreEdgeBranch β n i m) s := by
  have hs' := isOpen_Ioo.mem_nhds (legendreEdgeCell_subset_angular hβ m hs)
  by_cases hm : i.val ≤ m.val
  · rw [legendreEdgeBranch,ite_eq_left hm]
    exact (rightKernelBranch_contDiffOn_three _).contDiffAt hs'
  · rw [legendreEdgeBranch,ite_eq_right hm]
    exact (leftKernelBranch_contDiffOn_three _).contDiffAt hs'

theorem legendreEdgeBranch_deriv_eq_kernel (hβ : -1 < β) (i : Fin (n+1)) (m : Fin n) :
    deriv (legendreEdgeBranch β n i m) (legendreEdge β n m) =
      deriv (fun s => kernel s (legendreNode β n i)) (legendreEdge β n m) := by
  have h := legendreEdge_between hβ m
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds h.1 h.2] with s hs
  exact legendreEdgeBranch_eq_kernel hβ i m (Ioo_subset_Icc_self hs)

theorem legendreEdge_delta_bound (hβ : -1 < β) (i : Fin (n+1)) (m : Fin n) :
    |legendreSample β n i m.succ-legendreSample β n i m.castSucc| ≤
      legendreStep β n*legendreEdgeMaximum β n i m 1 := by
  let a := legendreNode β n m.castSucc
  let b := legendreNode β n m.succ
  let f := legendreEdgeBranch β n i m
  have h := (legendreEdge_geometry hβ m).1
  have hab : a ≤ b := le_of_lt ((legendreEdge_between hβ m).1.trans (legendreEdge_between hβ m).2)
  have hd (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt f (deriv f s) (Icc a b) s :=
    (((legendreEdgeBranch_contDiffAt hβ i m hs).differentiableAt
      (by norm_num)).hasDerivAt).hasDerivWithinAt
  have hM (s : ℝ) (hs : s ∈ Ico a b) : ‖deriv f s‖ ≤ legendreEdgeMaximum β n i m 1 := by
    rw [Real.norm_eq_abs,← iteratedDeriv_one]
    exact (legendreEdgeMaximum_spec hβ i m (by norm_num) (by norm_num)).2 s
      (Ico_subset_Icc_self hs)
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hd hM b (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs,h,mul_comm] at H
  change |f b - f a| ≤ _ at H
  have e₀ : f a = legendreSample β n i m.castSucc :=
    legendreEdgeBranch_eq_kernel hβ i m (left_mem_Icc.mpr hab)
  have e₁ : f b = legendreSample β n i m.succ :=
    legendreEdgeBranch_eq_kernel hβ i m (right_mem_Icc.mpr hab)
  rw [e₁,e₀] at H
  exact H

theorem legendreEdge_midpoint_delta_bound (hβ : -1 < β) (i : Fin (n+1)) (m : Fin n) :
    let h := legendreStep β n
    let s := legendreEdge β n m
    let t := legendreNode β n i
    |legendreSample β n i m.succ-legendreSample β n i m.castSucc -
        h*deriv (fun x => kernel x t) s| ≤ h^3*legendreEdgeMaximum β n i m 3/24 := by
  dsimp only
  let a := legendreNode β n m.castSucc
  let b := legendreNode β n m.succ
  let f := legendreEdgeBranch β n i m
  have hab : a ≤ b := le_of_lt ((legendreEdge_between hβ m).1.trans (legendreEdge_between hβ m).2)
  have hM (s : ℝ) (hs : s ∈ Icc a b) : |iteratedDeriv 3 f s| ≤ legendreEdgeMaximum β n i m 3 :=
    (legendreEdgeMaximum_spec hβ i m (by norm_num) (by norm_num)).2 s hs
  have H := Chains.SineContinuum.midpoint_increment_error hab
    (fun _ hs => legendreEdgeBranch_contDiffAt hβ i m hs) hM
  obtain ⟨hlen,hmid,_,_⟩ := legendreEdge_geometry hβ m
  have e₀ : legendreEdgeBranch β n i m a = legendreSample β n i m.castSucc :=
    legendreEdgeBranch_eq_kernel hβ i m (left_mem_Icc.mpr hab)
  have e₁ : legendreEdgeBranch β n i m b = legendreSample β n i m.succ :=
    legendreEdgeBranch_eq_kernel hβ i m (right_mem_Icc.mpr hab)
  have he : deriv f (legendreEdge β n m) =
      deriv (fun x => kernel x (legendreNode β n i)) (legendreEdge β n m) :=
    legendreEdgeBranch_deriv_eq_kernel hβ i m
  rw [hlen,← hmid,he,e₁,e₀] at H
  exact H

theorem legendreEdge_energy_midpoint_bound (hβ : -1 < β) (i : Fin (n+1)) (m : Fin n) :
    let h := legendreStep β n
    let a := legendreNode β n m.castSucc
    let b := legendreNode β n m.succ
    let x := legendreEdge β n m
    let f := legendreEdgeBranch β n i m
    |(∫ s in a..b, sin s*(deriv f s)^2)-h*(sin x*(deriv f x)^2)| ≤
      h^3*legendreEdgeWeightSecondMax β n i m/24 := by
  dsimp only
  let a := legendreNode β n m.castSucc
  let b := legendreNode β n m.succ
  let f := legendreEdgeBranch β n i m
  let F (s : ℝ) := sin s*(deriv f s)^2
  have hab : a ≤ b := le_of_lt ((legendreEdge_between hβ m).1.trans (legendreEdge_between hβ m).2)
  have hF (s : ℝ) (hs : s ∈ Icc a b) : ContDiffAt ℝ 2 F s := by
    have hd : ContDiffAt ℝ 2 (deriv f) s :=
      (legendreEdgeBranch_contDiffAt hβ i m hs).derivWithin (by norm_num)
    exact contDiff_sin.contDiffAt.mul (hd.pow 2)
  have hM (s : ℝ) (hs : s ∈ Icc a b) :
      |iteratedDeriv 2 F s| ≤ legendreEdgeWeightSecondMax β n i m := by
    simpa only [F,iteratedDeriv_one] using
      (legendreEdgeWeightSecondMax_spec hβ i m).2 s hs
  have H := Chains.SineContinuum.midpoint_rule_error hab hF hM
  obtain ⟨hlen,hmid,_,_⟩ := legendreEdge_geometry hβ m
  rwa [hlen,← hmid] at H

end
end PersymmetricExtremals.Finite.CosineModel
