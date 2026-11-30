import PersymmetricExtremals.Finite.CosineLegendreCells
import PersymmetricExtremals.Chains.SineContinuum.LegendreFormBranchBounds
import Mathlib.Topology.Order.Compact

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

def legendreEdgeCell (β : ℝ) (n : ℕ) (m : Fin n) : Set ℝ :=
  Icc (legendreNode β n m.castSucc) (legendreNode β n m.succ)

/-- The restriction is extended by its smooth branch at an endpoint which
coincides with the source node. -/
def legendreEdgeBranch (β : ℝ) (n : ℕ) (i : Fin (n+1)) (m : Fin n) : ℝ → ℝ :=
  if i.val ≤ m.val then rightKernelBranch (legendreNode β n i)
  else leftKernelBranch (legendreNode β n i)

private theorem legendreNode_le_iff (hβ : -1 < β) (i j : Fin (n+1)) :
    legendreNode β n i ≤ legendreNode β n j ↔ i.val ≤ j.val := by
  rw [← not_lt, ← not_lt, legendreNode_lt_iff hβ]

theorem legendreEdgeBranch_eq_kernel (hβ : -1 < β) (i : Fin (n+1)) (m : Fin n) :
    EqOn (legendreEdgeBranch β n i m) (fun s => kernel s (legendreNode β n i))
      (legendreEdgeCell β n m) := by
  intro x hx
  change x ∈ Icc (legendreNode β n m.castSucc) (legendreNode β n m.succ) at hx
  change legendreEdgeBranch β n i m x = kernel x (legendreNode β n i)
  unfold legendreEdgeBranch
  by_cases h : i.val ≤ m.val
  · have ht := (legendreNode_le_iff hβ i m.castSucc).mpr h
    rw [ite_eq_left h, kernel_right (ht.trans hx.1)]
  · have ht := (legendreNode_le_iff hβ m.succ i).mpr (by
      simp only [Fin.val_succ]
      omega)
    rw [ite_eq_right h, kernel_left (hx.2.trans ht)]

theorem legendreEdgeBranch_iteratedDeriv_continuousOn (hβ : -1 < β)
    (i : Fin (n+1)) (m : Fin n) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    ContinuousOn (iteratedDeriv j (legendreEdgeBranch β n i m)) (legendreEdgeCell β n m) := by
  have hr := (legendreNode_mem hβ m.succ).2
  have hl := (legendreNode_mem hβ m.castSucc).1
  have hsub₁ : legendreEdgeCell β n m ⊆ Ico (0:ℝ) π :=
    fun _ hx => ⟨hl.le.trans hx.1, hx.2.trans_lt hr⟩
  have hsub₂ : legendreEdgeCell β n m ⊆ Ioc (0:ℝ) π :=
    fun _ hx => ⟨hl.trans_le hx.1, hx.2.trans hr.le⟩
  unfold legendreEdgeBranch
  split
  · refine (((continuousOn_const (c := (π/2)*leftMode (legendreNode β n i))).mul
      (rightIterated_continuousOn hj hj')).mono hsub₂).congr ?_
    exact fun s _ => iteratedDeriv_rightKernelBranch j s _
  · refine (((continuousOn_const (c := (π/2)*rightMode (legendreNode β n i))).mul
      (leftIterated_continuousOn hj hj')).mono hsub₁).congr ?_
    exact fun s _ => iteratedDeriv_leftKernelBranch j s _

def legendreEdgeMaximum (β : ℝ) (n : ℕ) (i : Fin (n+1)) (m : Fin n) (j : ℕ) : ℝ :=
  sSup ((fun s => |iteratedDeriv j (legendreEdgeBranch β n i m) s|) ''
    legendreEdgeCell β n m)

theorem legendreEdgeMaximum_spec (hβ : -1 < β) (i : Fin (n+1)) (m : Fin n)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    (∃ s ∈ legendreEdgeCell β n m,
      legendreEdgeMaximum β n i m j = |iteratedDeriv j (legendreEdgeBranch β n i m) s|) ∧
    (∀ s ∈ legendreEdgeCell β n m,
      |iteratedDeriv j (legendreEdgeBranch β n i m) s| ≤ legendreEdgeMaximum β n i m j) := by
  let f := fun s => |iteratedDeriv j (legendreEdgeBranch β n i m) s|
  have hc : IsCompact (legendreEdgeCell β n m) := isCompact_Icc
  have hn : (legendreEdgeCell β n m).Nonempty := nonempty_Icc.mpr
    ((legendreEdge_between hβ m).1.trans (legendreEdge_between hβ m).2).le
  have hci := hc.image_of_continuousOn (legendreEdgeBranch_iteratedDeriv_continuousOn hβ i m hj hj').abs
  have hs : sSup (f '' legendreEdgeCell β n m) ∈ f '' legendreEdgeCell β n m :=
    hci.sSup_mem (hn.image f)
  obtain ⟨s, hsm, hfs⟩ := hs
  exact ⟨⟨s,hsm,hfs.symm⟩, fun y hy => le_csSup hci.bddAbove (mem_image_of_mem f hy)⟩

end
end PersymmetricExtremals.Finite.CosineModel
