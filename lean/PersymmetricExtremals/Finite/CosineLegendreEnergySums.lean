import PersymmetricExtremals.Chains.SineContinuum.LegendreFormEnergyParts
import PersymmetricExtremals.Finite.CosineLegendreEdgeMidpoint

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory Filter
open Chains.SineContinuum.LegendreForm
open scoped Topology
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem legendreEdge_gradient_integral_le (hβ : -1 < β) (i : Fin (n+1)) :
    let t := legendreNode β n i
    (∑ m : Fin n, ∫ s in legendreNode β n m.castSucc..legendreNode β n m.succ,
      sin s*(deriv (legendreEdgeBranch β n i m) s)^2) ≤
      ∫ s in 0..π, kernelGradientEnergy t s := by
  dsimp only
  let t := legendreNode β n i
  let u (m : ℕ) := ((m:ℝ)+legendreShift β)*legendreStep β n
  have ht := legendreNode_mem hβ i
  have hg := (kernel_energy_parts ht).1
  have huu {k : ℕ} (hk : k < n) : u k ≤ u (k+1) := by
    let m : Fin n := ⟨k,hk⟩
    exact ((legendreEdge_between hβ m).1.trans (legendreEdge_between hβ m).2).le
  have hu {k : ℕ} (hk : k ≤ n) : u k ∈ Ioo (0:ℝ) π :=
    legendreNode_mem hβ (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (n+1))
  have hE (m : Fin n) :
      (∫ s in u m.val..u (m.val+1), sin s*(deriv (legendreEdgeBranch β n i m) s)^2) =
        ∫ s in u m.val..u (m.val+1), kernelGradientEnergy t s := by
    apply intervalIntegral.integral_congr_Ioo_of_le (huu m.isLt)
    intro s hs
    have he : legendreEdgeBranch β n i m =ᶠ[𝓝 s] (fun x => kernel x t) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
      exact legendreEdgeBranch_eq_kernel hβ i m (Ioo_subset_Icc_self hx)
    change sin s*(deriv (legendreEdgeBranch β n i m) s)^2 =
      sin s*(deriv (fun x => kernel x t) s)^2
    rw [he.deriv_eq]
  have hig (k : ℕ) (hk : k < n) : IntervalIntegrable (kernelGradientEnergy t) volume (u k) (u (k+1)) := by
    apply hg.mono_set
    rw [uIcc_of_le (huu hk),uIcc_of_le pi_pos.le]
    exact Icc_subset_Icc (hu hk.le).1.le (hu (Nat.succ_le_of_lt hk)).2.le
  have hmono : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) π)] kernelGradientEnergy t := by
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all volume fun s hs => kernelGradientEnergy_nonneg t ⟨hs.1.le,hs.2⟩)
  have h0n : u 0 ≤ u n := by
    apply mul_le_mul_of_nonneg_right _ (legendreStep_pos hβ n).le
    rw [Nat.cast_zero]
    exact add_le_add (Nat.cast_nonneg (α := ℝ) n) le_rfl
  change (∑ m : Fin n, ∫ s in u m.val..u (m.val+1),
    sin s*(deriv (legendreEdgeBranch β n i m) s)^2) ≤ _
  simp_rw [hE]
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => ∫ s in u m..u (m+1), kernelGradientEnergy t s),
    intervalIntegral.sum_integral_adjacent_intervals hig]
  exact intervalIntegral.integral_mono_interval (hu (k := 0) (Nat.zero_le n)).1.le h0n
    (hu (k := n) le_rfl).2.le hmono hg

theorem legendreCell_potential_integral_sum (hβ : -1 < β) (i : Fin (n+1)) :
    let t := legendreNode β n i
    (∑ m : Fin (n+1), (1/4)*∫ s in legendreCell β n m, sin s*(kernel s t)^2) =
      ∫ s in 0..π, kernelPotentialEnergy t s := by
  dsimp only
  let t := legendreNode β n i
  let P := kernelPotentialEnergy t
  let b := legendreBoundary β n
  have ha (m : Fin (n+1)) : b m.val ≤ b (m.val+1) := by
    have hn := legendreBoundary_atNode hβ m m
    exact ((hn.1.mpr le_rfl).trans (hn.2.mpr le_rfl)).le
  have hP := (kernel_energy_parts (legendreNode_mem hβ i)).2.1
  have hi (k : ℕ) (hk : k < n+1) : IntervalIntegrable P volume (b k) (b (k+1)) := by
    let m : Fin (n+1) := ⟨k,hk⟩
    have h := legendreBoundary_outerBounds hβ m
    apply hP.mono_set
    rw [uIcc_of_le (ha m),uIcc_of_le pi_pos.le]
    exact Icc_subset_Icc h.1 h.2
  have hE (m : Fin (n+1)) :
      (1/4)*(∫ s in legendreCell β n m, sin s*(kernel s t)^2) =
        ∫ s in b m.val..b (m.val+1), P s := by
    rw [intervalIntegral.integral_of_le (ha m)]
    change (1/4)*(∫ s in Icc (b m.val) (b (m.val+1)), sin s*(kernel s t)^2) =
        ∫ s in Ioc (b m.val) (b (m.val+1)), (1/4)*sin s*(kernel s t)^2
    rw [integral_Icc_eq_integral_Ioc,← MeasureTheory.integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    ring
  change (∑ m : Fin (n+1), (1/4)*∫ s in legendreCell β n m, sin s*(kernel s t)^2) =
    ∫ s in 0..π, P s
  simp_rw [hE]
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => ∫ s in b m..b (m+1), P s),
    intervalIntegral.sum_integral_adjacent_intervals hi]
  have h₀ : b 0=0 := by simp [b,legendreBoundary]
  have h₁ : b (n+1)=π := by simp [b,legendreBoundary]
  rw [h₀,h₁]

end
end PersymmetricExtremals.Finite.CosineModel
