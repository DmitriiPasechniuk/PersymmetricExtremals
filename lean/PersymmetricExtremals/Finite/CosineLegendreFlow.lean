import PersymmetricExtremals.Finite.CosineLegendreCells
import PersymmetricExtremals.Finite.CosineLegendreForm
import PersymmetricExtremals.Finite.GroundFlow

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory
open Chains.SineContinuum Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

def legendreSample (β : ℝ) (n : ℕ) (i m : Fin (n+1)) : ℝ :=
  kernel (legendreNode β n m) (legendreNode β n i)

def legendreGroundFlow (β : ℝ) (n : ℕ) (i m : Fin (n+1)) : ℝ :=
  ∫ s in (legendreBoundary β n m.val)..(legendreBoundary β n (m.val+1)),
    kernelGroundIntegrand (legendreNode β n i) s

def legendreEdgeFlow (β : ℝ) (n : ℕ) (i : Fin (n+1)) (m : Fin n) : ℝ :=
  kernelFlux (legendreNode β n i) (legendreEdge β n m)

def legendreScale (β : ℝ) (n : ℕ) : ℝ :=
  legendreStep β n / (2 * sin (legendreShift β * legendreStep β n))

theorem legendreGroundFlow_setIntegral (hβ : -1 < β) (i m : Fin (n+1)) :
    legendreGroundFlow β n i m =
      (1/4) * ∫ s in legendreCell β n m, sin s * kernel s (legendreNode β n i) := by
  have hm := legendreBoundary_atNode hβ m m
  have hab := ((hm.1.mpr le_rfl).trans (hm.2.mpr le_rfl)).le
  unfold legendreGroundFlow kernelGroundIntegrand legendreCell
  simp_rw [mul_assoc (1/4 : ℝ)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc]

theorem legendreFlow_outgoing (hβ : -1 < β) (i m : Fin (n+1)) :
    outgoing (legendreEdgeFlow β n i) m =
      kernelFlux (legendreNode β n i) (legendreBoundary β n (m.val+1)) := by
  unfold outgoing
  split
  · rename_i h
    rw [legendreBoundary_inner β (⟨m.val,h⟩ : Fin n)]
    rfl
  · rename_i h
    rw [legendreBoundary, ite_eq_right (by omega), ite_eq_right (by omega),
      kernelFlux_pi (legendreNode_mem hβ i).2]

theorem legendreFlow_incoming (hβ : -1 < β) (i m : Fin (n+1)) :
    incoming (legendreEdgeFlow β n i) m =
      kernelFlux (legendreNode β n i) (legendreBoundary β n m.val) := by
  unfold incoming
  split
  · rename_i h
    let k : Fin n := ⟨m.val-1,by have := m.isLt; omega⟩
    have hb := legendreBoundary_inner β k
    have hk : k.val+1 = m.val := by dsimp [k]; omega
    rw [hk] at hb
    rw [hb]
    rfl
  · rename_i h
    rw [show m.val = 0 by omega, legendreBoundary, ite_eq_left rfl,
      kernelFlux_zero (legendreNode_mem hβ i).1]

theorem legendreFlow_divergence (hβ : -1 < β) (i m : Fin (n+1)) :
    legendreGroundFlow β n i m + outgoing (legendreEdgeFlow β n i) m -
      incoming (legendreEdgeFlow β n i) m = if m = i then 1 else 0 := by
  rw [legendreFlow_outgoing hβ, legendreFlow_incoming hβ]
  have h := (legendreCell_balance hβ i m).2
  change _ - _ + legendreGroundFlow β n i m = _ at h
  linarith only [h]

def legendreEdgeResidual (hβ : -1 < β) (i : Fin (n+1)) (m : Fin n) : ℝ :=
  edgeConductance (betaModel hβ n) (betaGround hβ n) m *
      (legendreSample β n i m.succ - legendreSample β n i m.castSucc) +
    legendreScale β n * legendreEdgeFlow β n i m

def legendreGroundResidual (hβ : -1 < β) (i m : Fin (n+1)) : ℝ :=
  groundConductance (betaModel hβ n) (betaGround hβ n) m * legendreSample β n i m -
    legendreScale β n * legendreGroundFlow β n i m

theorem legendreEdgeResidual_eq (hβ : -1 < β) (i : Fin (n+1)) (m : Fin n) :
    legendreEdgeResidual hβ i m =
      edgeConductance (betaModel hβ n) (betaGround hβ n) m *
        (legendreSample β n i m.succ - legendreSample β n i m.castSucc) -
      legendreScale β n * sin (legendreEdge β n m) *
        deriv (fun s => kernel s (legendreNode β n i)) (legendreEdge β n m) := by
  have h := legendreEdge_between hβ m
  have he : legendreEdge β n m ∈ Ioo 0 π :=
    ⟨(legendreNode_mem hβ m.castSucc).1.trans h.1,
      h.2.trans (legendreNode_mem hβ m.succ).2⟩
  have hne := (legendreBoundary_ne_node hβ m.castSucc i).2
  rw [Fin.val_castSucc, legendreBoundary_inner] at hne
  unfold legendreEdgeResidual legendreEdgeFlow
  rw [kernelFlux_eq_neg_sin_deriv (legendreNode_mem hβ i) ⟨he.1.le,he.2.le⟩ hne]
  ring

theorem legendreGroundResidual_eq (hβ : -1 < β) (i m : Fin (n+1)) :
    legendreGroundResidual hβ i m =
      (1-cos (legendreStep β n/2)) * betaGround hβ n m^2 * legendreSample β n i m -
      legendreStep β n/(8*sin (legendreShift β * legendreStep β n)) *
        ∫ s in legendreCell β n m, sin s * kernel s (legendreNode β n i) := by
  unfold legendreGroundResidual groundConductance legendreScale
  rw [model_topEigenvalue (by norm_num) (betaRight_pos hβ), topNode,
    legendreGroundFlow_setIntegral hβ]
  unfold legendreStep
  rw [show (1/2:ℝ)*step n (1/2) (betaRight β) = step n (1/2) (betaRight β)/2 by ring]
  ring

theorem legendreNetwork_residual (hβ : -1 < β) (i : Fin (n+1)) :
    networkQuadratic (betaModel hβ n) (betaGround hβ n) (legendreSample β n i) -
        legendreScale β n * legendreSample β n i i =
      (∑ m, legendreSample β n i m * legendreGroundResidual hβ i m) +
      ∑ m : Fin n, legendreEdgeResidual hβ i m *
        (legendreSample β n i m.succ - legendreSample β n i m.castSucc) := by
  let ψ := legendreSample β n i
  let c := edgeConductance (betaModel hβ n) (betaGround hβ n)
  let d := groundConductance (betaModel hβ n) (betaGround hβ n)
  let k := legendreScale β n
  let j := legendreEdgeFlow β n i
  let g := legendreGroundFlow β n i
  have he := flow_point_evaluation j g ψ i (legendreFlow_divergence hβ i)
  have hg (m : Fin (n+1)) : ψ m * legendreGroundResidual hβ i m =
      d m * ψ m^2 - k*(g m*ψ m) := by
    change ψ m * (d m * ψ m - k*g m) = _
    ring
  have hj (m : Fin n) :
      legendreEdgeResidual hβ i m * (ψ m.succ-ψ m.castSucc) =
        c m * (ψ m.succ-ψ m.castSucc)^2 - k*(j m*(ψ m.castSucc-ψ m.succ)) := by
    change (c m * (ψ m.succ-ψ m.castSucc) + k*j m)*(ψ m.succ-ψ m.castSucc) = _
    ring
  have hgs : (∑ m, ψ m * legendreGroundResidual hβ i m) =
      (∑ m, d m * ψ m^2) - k*(∑ m, g m*ψ m) := by
    simp_rw [hg]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hjs : (∑ m : Fin n,
      legendreEdgeResidual hβ i m * (ψ m.succ-ψ m.castSucc)) =
      (∑ m, c m*(ψ m.succ-ψ m.castSucc)^2) -
        k*(∑ m, j m*(ψ m.castSucc-ψ m.succ)) := by
    simp_rw [hj]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  change (∑ m, d m*ψ m^2) + (∑ m, c m*(ψ m.succ-ψ m.castSucc)^2) - k*ψ i =
    (∑ m, ψ m*legendreGroundResidual hβ i m) +
      ∑ m, legendreEdgeResidual hβ i m*(ψ m.succ-ψ m.castSucc)
  rw [hgs, hjs]
  linarith only [congrArg (fun v : ℝ => k*v) he]

end
end PersymmetricExtremals.Finite.CosineModel
