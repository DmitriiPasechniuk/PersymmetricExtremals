import PersymmetricExtremals.Finite.CosineLegendreMaxima
import PersymmetricExtremals.Finite.CosineLegendreSums
import PersymmetricExtremals.Chains.SineContinuum.LegendreWeightedBounds

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem legendreEdgeCell_subset_angular (hβ : -1 < β) (m : Fin n) :
    legendreEdgeCell β n m ⊆ Ioo (0:ℝ) π := by
  intro s hs
  exact ⟨(legendreNode_mem hβ m.castSucc).1.trans_le hs.1,
    hs.2.trans_lt (legendreNode_mem hβ m.succ).2⟩

theorem edgeBranch_gradientWeightSecond (hβ : -1 < β)
    (i : Fin (n+1)) (m : Fin n) {s : ℝ} (hs : s ∈ legendreEdgeCell β n m) :
    let f := legendreEdgeBranch β n i m
    iteratedDeriv 2 (fun x => sin x * (iteratedDeriv 1 f x)^2) s =
      -sin s*(iteratedDeriv 1 f s)^2 +
        4*cos s*iteratedDeriv 1 f s*iteratedDeriv 2 f s +
        2*sin s*((iteratedDeriv 2 f s)^2+iteratedDeriv 1 f s*iteratedDeriv 3 f s) := by
  dsimp only
  unfold legendreEdgeBranch
  split
  · exact rightKernelBranch_gradientWeightSecond _ (legendreEdgeCell_subset_angular hβ m hs)
  · exact leftKernelBranch_gradientWeightSecond _ (legendreEdgeCell_subset_angular hβ m hs)

theorem edgeBranch_gradientWeightSecond_continuousOn (hβ : -1 < β) (i : Fin (n+1))
    (m : Fin n) :
    ContinuousOn
      (iteratedDeriv 2 (fun x => sin x * (iteratedDeriv 1 (legendreEdgeBranch β n i m) x)^2))
      (legendreEdgeCell β n m) := by
  have h₁ := legendreEdgeBranch_iteratedDeriv_continuousOn hβ i m (j := 1) (by norm_num) (by norm_num)
  have h₂ := legendreEdgeBranch_iteratedDeriv_continuousOn hβ i m (j := 2) (by norm_num) (by norm_num)
  have h₃ := legendreEdgeBranch_iteratedDeriv_continuousOn hβ i m (j := 3) (by norm_num) (by norm_num)
  have hcos : ContinuousOn (fun x => 4*cos x) (legendreEdgeCell β n m) :=
    continuousOn_const.mul continuous_cos.continuousOn
  have hsin : ContinuousOn (fun x => 2*sin x) (legendreEdgeCell β n m) :=
    continuousOn_const.mul continuous_sin.continuousOn
  refine (((continuous_sin.neg.continuousOn.mul (h₁.pow 2)).add ((hcos.mul h₁).mul h₂)).add
    (hsin.mul ((h₂.pow 2).add (h₁.mul h₃)))).congr ?_
  exact fun _ hs => edgeBranch_gradientWeightSecond hβ i m hs

def legendreEdgeWeightSecondMax (β : ℝ) (n : ℕ) (i : Fin (n+1)) (m : Fin n) : ℝ :=
  sSup ((fun s => |iteratedDeriv 2
    (fun x => sin x * (iteratedDeriv 1 (legendreEdgeBranch β n i m) x)^2) s|) ''
      legendreEdgeCell β n m)

theorem legendreEdgeWeightSecondMax_spec (hβ : -1 < β) (i : Fin (n+1)) (m : Fin n) :
    let f := legendreEdgeBranch β n i m
    let g := fun x => sin x*(iteratedDeriv 1 f x)^2
    (∃ s ∈ legendreEdgeCell β n m, legendreEdgeWeightSecondMax β n i m = |iteratedDeriv 2 g s|) ∧
    ∀ s ∈ legendreEdgeCell β n m, |iteratedDeriv 2 g s| ≤ legendreEdgeWeightSecondMax β n i m := by
  dsimp only
  let g := fun x : ℝ => sin x*(iteratedDeriv 1 (legendreEdgeBranch β n i m) x)^2
  let w := fun s : ℝ => |iteratedDeriv 2 g s|
  have hc : IsCompact (legendreEdgeCell β n m) := isCompact_Icc
  have hn : (legendreEdgeCell β n m).Nonempty :=
    nonempty_Icc.mpr ((legendreEdge_between hβ m).1.trans (legendreEdge_between hβ m).2).le
  have him : IsCompact (w '' legendreEdgeCell β n m) :=
    hc.image_of_continuousOn (edgeBranch_gradientWeightSecond_continuousOn hβ i m).abs
  have hsup := him.sSup_mem (hn.image w)
  obtain ⟨s,hs,he⟩ := hsup
  exact ⟨⟨s,hs,he.symm⟩, fun x hx => le_csSup him.bddAbove (mem_image_of_mem w hx)⟩

theorem legendreEdge_geometry (hβ : -1 < β) (m : Fin n) :
    let a := legendreNode β n m.castSucc
    let b := legendreNode β n m.succ
    let x := legendreEdge β n m
    let h := legendreStep β n
    b-a=h ∧ x=(a+b)/2 ∧ b ≤ 4*a ∧ π-a ≤ 2*(π-x) := by
  have hv : (1/3:ℝ) ≤ legendreShift β := by
    unfold legendreShift center betaRight
    linarith
  have hh := legendreStep_pos hβ n
  have hms : (m.val:ℝ)+1 ≤ n := by exact_mod_cast m.isLt
  dsimp only
  unfold legendreNode legendreEdge
  simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  refine ⟨by ring,by ring,?_,?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hv,Nat.cast_nonneg (α := ℝ) m.val]) hh.le
  · rw [← legendreStep_mul hβ n]
    nlinarith only [mul_le_mul_of_nonneg_right hms hh.le, mul_nonneg (by linarith only [hv]) hh.le]

end
end PersymmetricExtremals.Finite.CosineModel
