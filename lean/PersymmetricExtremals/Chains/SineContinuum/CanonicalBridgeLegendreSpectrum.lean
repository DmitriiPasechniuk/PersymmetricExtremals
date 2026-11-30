import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeLegendreNorm
import PersymmetricExtremals.Chains.StringMeasure.StringBridgePositiveSpectrum

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum StringMeasure MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section

/-- The index zero here denotes the first positive derivative mode, with
Legendre degree one. -/
def canonicalBridgeLevel (n : ℕ) : ℝ :=
  (canonicalBridgeDegree (n+1))⁻¹

theorem canonicalBridgeLevel_pos (n : ℕ) : 0 < canonicalBridgeLevel n :=
  inv_pos.mpr (canonicalBridgeDegree_pos (Nat.succ_pos _))

theorem canonicalBridgeLevel_strictAnti : StrictAnti canonicalBridgeLevel := by
  intro m n h
  exact (inv_lt_inv₀ (canonicalBridgeDegree_pos (Nat.succ_pos n))
    (canonicalBridgeDegree_pos (Nat.succ_pos m))).2
    (shifted_eigenvalue_strictMono (Nat.succ_lt_succ h))

theorem canonicalBridgeLevel_partial_sum (N : ℕ) :
    (∑ n ∈ Finset.range N, canonicalBridgeLevel n) = 1-1/((N:ℝ)+1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    have h₁ : (N:ℝ)+1 ≠ 0 := by positivity
    have h₂ : (N:ℝ)+2 ≠ 0 := by positivity
    simp only [canonicalBridgeLevel,canonicalBridgeDegree,Nat.cast_succ]
    rw [show (N:ℝ)+1+1 = (N:ℝ)+2 by ring]
    field_simp [h₁,h₂]
    ring

/-- The positive levels supply the whole trace, so there are no
additional positive eigenvalues or repetitions in the sorted list. -/
theorem canonicalBridgeLegendre_spectral_list (n : ℕ) :
    (bridgeIntegralData canonicalBridgeMeasure).eigenvalue n = canonicalBridgeLevel n := by
  classical
  let θ := canonicalBridgeMeasure
  let D := bridgeIntegralData θ
  have hTrace : (∑' i, D.eig i) = 1 := by
    have h := bridgeIntegralOperator_hasSum_trace θ D.basis
    simpa only [PositiveSpectralData.diagonal_eq] using h.tsum_eq
  have hExists (j : ℕ) : ∃ i : D.Index, D.eig i = canonicalBridgeLevel j := by
    have hv : canonicalBridgeLegendreMode (j+1) ≠ 0 := by
      intro he
      have H := canonicalBridgeLegendreMode_norm (Nat.succ_pos j)
      rw [he,norm_zero] at H
      norm_num at H
    exact D.index_of_eigenvector (bridgeIntegralOperator_positive θ).isSymmetric hv
      (canonicalBridgeLegendreMode_eigen (Nat.succ_pos j))
  let idx (j : ℕ) : D.Index := Classical.choose (hExists j)
  have hIdx (j : ℕ) : D.eig (idx j) = canonicalBridgeLevel j :=
    Classical.choose_spec (hExists j)
  have hInj : Function.Injective idx := by
    intro j k he
    apply canonicalBridgeLevel_strictAnti.injective
    rw [← hIdx j,← hIdx k,he]
  let e : ℕ ↪ D.Index := ⟨idx,hInj⟩
  have hAll (i : D.Index) (hi : 0 < D.eig i) : ∃ j, idx j=i := by
    by_contra h
    obtain ⟨N,hN⟩ := exists_nat_gt (D.eig i)⁻¹
    have hNot : i ∉ (Finset.range N).map e := by
      intro hm
      obtain ⟨j,_,hj⟩ := Finset.mem_map.1 hm
      exact h ⟨j,hj⟩
    have hS := D.summable.sum_le_tsum (insert i ((Finset.range N).map e))
      (fun j _ => D.nonneg j)
    rw [Finset.sum_insert hNot,Finset.sum_map,hTrace] at hS
    change D.eig i+(∑ j ∈ Finset.range N, D.eig (idx j)) ≤ 1 at hS
    simp only [hIdx,canonicalBridgeLevel_partial_sum] at hS
    have hL := mul_lt_mul_of_pos_right hN hi
    rw [inv_mul_cancel₀ hi.ne'] at hL
    have hN₀ : 0 < (N:ℝ)+1 := by positivity
    have hR : 1/((N:ℝ)+1) < D.eig i := by
      apply (div_lt_iff₀ hN₀).2
      calc
        1 < (N:ℝ)*D.eig i := hL
        _ ≤ D.eig i*((N:ℝ)+1) := by nlinarith only [hi.le]
    linarith only [hS,hR]
  have hStrict : StrictAnti (D.eig ∘ idx) := by
    intro j k hjk
    change D.eig (idx k) < D.eig (idx j)
    rw [hIdx k,hIdx j]
    exact canonicalBridgeLevel_strictAnti hjk
  have hPositive (k : ℕ) : 0<D.eig (idx k) := by
    rw [hIdx]
    exact canonicalBridgeLevel_pos k
  change spectralSorted D.summable n = canonicalBridgeLevel n
  rw [spectralSorted_of_positive_enumeration D.summable idx hStrict hPositive hAll n,hIdx]

end
end PersymmetricExtremals.Chains.SineContinuum
