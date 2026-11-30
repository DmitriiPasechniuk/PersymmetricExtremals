import PersymmetricExtremals.Finite.CosineGround
import PersymmetricExtremals.Chains.SineContinuum.LegendreFormFlux

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory
open Chains.SineContinuum.LegendreForm
noncomputable section

def legendreShift (β : ℝ) : ℝ := center (1/2) (betaRight β)

def legendreStep (β : ℝ) (n : ℕ) : ℝ := step n (1/2) (betaRight β)

def legendreNode (β : ℝ) (n : ℕ) (i : Fin (n+1)) : ℝ :=
  (i.val + legendreShift β) * legendreStep β n

def legendreEdge (β : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  (i.val + legendreShift β + 1/2) * legendreStep β n

/-- The boundary indexed by (k) has printed index (k-1/2). -/
def legendreBoundary (β : ℝ) (n k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k ≤ n then ((k : ℝ) + legendreShift β - 1/2) * legendreStep β n
  else π

def legendreCell (β : ℝ) (n : ℕ) (i : Fin (n+1)) : Set ℝ :=
  Icc (legendreBoundary β n i.val) (legendreBoundary β n (i.val+1))

theorem legendreShift_pos {β : ℝ} (hβ : -1 < β) : 0 < legendreShift β := by
  unfold legendreShift center
  linarith [betaRight_pos hβ]

theorem legendreStep_pos {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    0 < legendreStep β n :=
  step_pos (by norm_num) (betaRight_pos hβ)

theorem legendreStep_mul {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    ((n : ℝ) + 2 * legendreShift β) * legendreStep β n = π := by
  rw [show (n : ℝ)+2*legendreShift β = size n (1/2) (betaRight β) by
    unfold legendreShift center size
    ring]
  exact size_mul_step (by norm_num) (betaRight_pos hβ)

theorem legendreNode_mem {β : ℝ} (hβ : -1 < β) {n : ℕ} (i : Fin (n+1)) :
    legendreNode β n i ∈ Ioo 0 π := by
  have hv := legendreShift_pos hβ
  have hh := legendreStep_pos hβ n
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold legendreNode
  exact ⟨mul_pos (by positivity) hh, by
    rw [← legendreStep_mul hβ n]
    exact mul_lt_mul_of_pos_right (by linarith) hh⟩

theorem legendreNode_lt_iff {β : ℝ} (hβ : -1 < β) {n : ℕ} (i j : Fin (n+1)) :
    legendreNode β n i < legendreNode β n j ↔ i.val < j.val := by
  unfold legendreNode
  rw [mul_lt_mul_iff_left₀ (legendreStep_pos hβ n), add_lt_add_iff_right]
  exact_mod_cast Iff.rfl

theorem legendreEdge_between {β : ℝ} (hβ : -1 < β) {n : ℕ} (i : Fin n) :
    legendreNode β n i.castSucc < legendreEdge β n i ∧
      legendreEdge β n i < legendreNode β n i.succ := by
  have hh := legendreStep_pos hβ n
  unfold legendreNode legendreEdge
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  exact ⟨mul_lt_mul_of_pos_right (by linarith) hh,
    mul_lt_mul_of_pos_right (by linarith) hh⟩

theorem legendreBoundary_inner (β : ℝ) {n : ℕ} (i : Fin n) :
    legendreBoundary β n (i.val+1) = legendreEdge β n i := by
  rw [legendreBoundary, ite_eq_right (by omega), ite_eq_left (by omega), legendreEdge]
  push_cast
  ring

theorem legendreBoundary_atNode {β : ℝ} (hβ : -1 < β) {n : ℕ} (i j : Fin (n+1)) :
    (legendreBoundary β n i.val < legendreNode β n j ↔ i.val ≤ j.val) ∧
    (legendreNode β n j < legendreBoundary β n (i.val+1) ↔ j.val ≤ i.val) := by
  have hh := legendreStep_pos hβ n
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  constructor
  · by_cases h : i.val = 0
    · simp [legendreBoundary, h, (legendreNode_mem hβ j).1]
    rw [legendreBoundary, ite_eq_right h, ite_eq_left hi, legendreNode, mul_lt_mul_iff_left₀ hh]
    constructor
    · intro hc
      by_contra! hbad
      have hh' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hbad
      linarith
    · intro hc
      have hh' : (i.val : ℝ) ≤ j.val := by exact_mod_cast hc
      linarith
  · by_cases h : i.val = n
    · simp [legendreBoundary, h, (legendreNode_mem hβ j).2, hj]
    have hib : i.val + 1 ≤ n := by omega
    rw [legendreBoundary, ite_eq_right (by omega), ite_eq_left hib, legendreNode, mul_lt_mul_iff_left₀ hh]
    push_cast
    constructor
    · intro hc
      by_contra! hbad
      have hh' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hbad
      linarith
    · intro hc
      have hh' : (j.val : ℝ) ≤ i.val := by exact_mod_cast hc
      linarith

theorem legendreBoundary_ne_node {β : ℝ} (hβ : -1 < β) {n : ℕ} (i j : Fin (n+1)) :
    legendreBoundary β n i.val ≠ legendreNode β n j ∧
    legendreBoundary β n (i.val+1) ≠ legendreNode β n j := by
  have hh := (legendreStep_pos hβ n).ne'
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  constructor
  · by_cases h : i.val = 0
    · rw [legendreBoundary, ite_eq_left h]
      exact (legendreNode_mem hβ j).1.ne
    rw [legendreBoundary, ite_eq_right h, ite_eq_left hi, legendreNode]
    intro he
    have he' := mul_right_cancel₀ hh he
    rcases le_or_gt i.val j.val with hle | hlt
    · have hh' : (i.val : ℝ) ≤ j.val := by exact_mod_cast hle
      linarith
    · have hh' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hlt
      linarith
  · by_cases h : i.val = n
    · rw [legendreBoundary, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact (legendreNode_mem hβ j).2.ne'
    have hib : i.val + 1 ≤ n := by omega
    rw [legendreBoundary, ite_eq_right (by omega), ite_eq_left hib, legendreNode]
    intro he
    have he' := mul_right_cancel₀ hh he
    push_cast at he'
    rcases le_or_gt j.val i.val with hle | hlt
    · have hh' : (j.val : ℝ) ≤ i.val := by exact_mod_cast hle
      linarith
    · have hh' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      linarith

theorem legendreBoundary_outerBounds {β : ℝ} (hβ : -1 < β) {n : ℕ} (i : Fin (n+1)) :
    0 ≤ legendreBoundary β n i.val ∧ legendreBoundary β n (i.val+1) ≤ π := by
  have hv := legendreShift_pos hβ
  have hh := legendreStep_pos hβ n
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  constructor
  · by_cases h : i.val = 0
    · simp [legendreBoundary, h]
    rw [legendreBoundary, ite_eq_right h, ite_eq_left hi]
    have hi' : (1:ℝ) ≤ i.val := by exact_mod_cast Nat.pos_of_ne_zero h
    exact mul_nonneg (by linarith) hh.le
  · by_cases h : i.val = n
    · simp [legendreBoundary, h]
    have hib : i.val+1 ≤ n := by omega
    have hi' : (i.val : ℝ)+1 ≤ n := by exact_mod_cast hib
    rw [legendreBoundary, ite_eq_right (by omega), ite_eq_left hib, ← legendreStep_mul hβ n]
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hh.le

theorem legendreCell_no_edge_source {β : ℝ} (hβ : -1 < β) {n : ℕ}
    (i : Fin (n+1)) (m : Fin n) :
    legendreNode β n i ∉ Ioo (legendreNode β n m.castSucc) (legendreNode β n m.succ) := by
  intro h
  have h₁ := (legendreNode_lt_iff hβ m.castSucc i).mp h.1
  have h₂ := (legendreNode_lt_iff hβ i m.succ).mp h.2
  simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
  omega

theorem legendreCell_center_length {β : ℝ} {n : ℕ} (i : Fin (n+1))
    (hi₀ : 0 < i.val) (hiₙ : i.val < n) :
    legendreBoundary β n (i.val+1) - legendreBoundary β n i.val = legendreStep β n ∧
      (legendreBoundary β n (i.val+1) + legendreBoundary β n i.val) / 2 =
        legendreNode β n i := by
  rw [legendreBoundary, ite_eq_right (by omega), ite_eq_left (by omega), legendreBoundary,
    ite_eq_right hi₀.ne', ite_eq_left hiₙ.le, legendreNode]
  push_cast
  constructor <;> ring

theorem legendreCell_balance {β : ℝ} (hβ : -1 < β) {n : ℕ} (i m : Fin (n+1)) :
    let t := legendreNode β n i
    let a := legendreBoundary β n m.val
    let b := legendreBoundary β n (m.val+1)
    IntervalIntegrable (kernelGroundIntegrand t) volume a b ∧
    kernelFlux t b - kernelFlux t a + (∫ s in a..b, kernelGroundIntegrand t s) =
      if m = i then 1 else 0 := by
  dsimp only
  have h := legendreBoundary_atNode hβ m i
  have hm := legendreBoundary_atNode hβ m m
  have hab := ((hm.1.mpr le_rfl).trans (hm.2.mpr le_rfl)).le
  have ho := legendreBoundary_outerBounds hβ m
  have hn := legendreBoundary_ne_node hβ m i
  have he := kernelFlux_balance (legendreNode_mem hβ i) ho.1 hab ho.2 hn.1 hn.2
  let t := legendreNode β n i
  let a := legendreBoundary β n m.val
  let b := legendreBoundary β n (m.val+1)
  have heq : a < t ∧ t < b ↔ m = i := by
    exact (and_congr h.1 h.2).trans
      ⟨fun h => Fin.ext (le_antisymm h.1 h.2), fun eq => eq ▸ ⟨le_rfl, le_rfl⟩⟩
  refine ⟨he.1, ?_⟩
  by_cases hmi : m = i
  · rw [ite_eq_left hmi]
    rw [ite_eq_left (heq.mpr hmi)] at he
    exact he.2
  · rw [ite_eq_right hmi]
    rw [ite_eq_right (fun ht => hmi (heq.mp ht))] at he
    exact he.2

/-- The range of indices for the edge sum in (A.7). -/
def legendreEdgeSumRange (n : ℕ) : Finset ℕ := Finset.range n

/-- The range of interior vertices for the cell sum in (A.8). -/
def legendreCellSumRange (n : ℕ) : Finset ℕ := Finset.Ioo 0 n

end
end PersymmetricExtremals.Finite.CosineModel
