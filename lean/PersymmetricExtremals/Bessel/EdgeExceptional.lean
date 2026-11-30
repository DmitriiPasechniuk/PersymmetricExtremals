import PersymmetricExtremals.Bessel.GapSum
import PersymmetricExtremals.Bessel.EdgeLimits
import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeLegendreSpectrum

/-! The exponent `-1/2` is the only one with Chebyshev-type edge ratios. With
`r_k = (j_{a,1}/j_{a,k})^2`, the gap sum at the first zero gives
`h_a = ∑_{k ≥ 2} r_k/(1-r_k) = (a+1)/2`. If `r_k = (2k-1)^{-2}` for all `k`, then `h_a = 1/4`.
If the transformed levels `r_{j+1}/((1-r_{j+1})h_a)` are the eigenvalues `1/(j(j+1))` of the
operator of the uniform measure, the squared zeros are quadratic in `k`, and the gap sum at the
second zero forces `h_a = 1/4`. In both cases `a = -1/2`.
-/
namespace PersymmetricExtremals.Bessel
noncomputable section
open Filter Set Real
open scoped Topology BigOperators

/-- `∑_{j ≥ 0} 1/((j+1)(j+2)) = 1`. -/
theorem hasSum_inv_succ_mul_succ_succ :
    HasSum (fun j : ℕ => 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity)]
  have hp (N : ℕ) : (∑ j ∈ Finset.range N, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) =
      1 - 1 / ((N : ℝ) + 1) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  simp_rw [hp]
  have h : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- `∑_{j ≥ 0} 1/((j+1)(j+4)) = 11/18`. -/
theorem hasSum_inv_succ_mul_add_four :
    HasSum (fun j : ℕ => 1 / (((j : ℝ) + 1) * ((j : ℝ) + 4))) (11 / 18) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity)]
  have hp (N : ℕ) : (∑ j ∈ Finset.range N, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 4))) =
      11 / 18 - (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 2) + 1 / ((N : ℝ) + 3)) / 3 := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  simp_rw [hp]
  have h1 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h3 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have := (tendsto_const_nhds (x := (11 / 18 : ℝ))).sub (((h1.add h2).add h3).div_const 3)
  simpa only [add_zero, zero_div, sub_zero] using this

/-- The transformed edge term `r/(1-r)` of a ratio `r = σ_0/σ_k` is `σ_0/(σ_k - σ_0)`. -/
theorem ratio_transform {a : ℝ} (ha : -1 < a) {k : ℕ} (hk : k ≠ 0) :
    (positiveZero a ha 0 / positiveZero a ha k) ^ 2 /
        (1 - (positiveZero a ha 0 / positiveZero a ha k) ^ 2) =
      sigma a ha 0 / (sigma a ha k - sigma a ha 0) := by
  rw [positiveZero_ratio_sq]
  have h0 := spectralZero_pos ha (sigma_mem ha 0)
  have hk0 := spectralZero_pos ha (sigma_mem ha k)
  have hlt : sigma a ha 0 < sigma a ha k := sigma_strictMono ha (Nat.pos_of_ne_zero hk)
  have hne : sigma a ha k - sigma a ha 0 ≠ 0 := by linarith
  rw [one_sub_div hk0.ne']
  field_simp

/-- The shape of the transformed Bessel edge spectrum:
`∑_{k ≥ 2} r_k/(1-r_k) = (a+1)/2` with `r_k = (j_{a,1}/j_{a,k})^2` (Lean index `k+1`). -/
theorem edge_shape_hasSum {a : ℝ} (ha : -1 < a) :
    HasSum (fun k : ℕ => (positiveZero a ha 0 / positiveZero a ha (k + 1)) ^ 2 /
      (1 - (positiveZero a ha 0 / positiveZero a ha (k + 1)) ^ 2)) ((a + 1) / 2) := by
  have h := (hasSum_nat_add_iff' 1).mpr (sigma_gap_hasSum ha 0)
  simp only [Finset.range_one, Finset.sum_singleton, ite_true, sub_zero] at h
  convert h using 1
  funext k
  rw [ratio_transform ha (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero k)]

/-- The Bessel edge ratios are `(2k-1)^{-2}` for all `k` exactly for `a = -1/2`. -/
theorem edge_ratio_exceptional {a : ℝ} (ha : -1 < a) :
    (∀ k : ℕ, (positiveZero a ha 0 / positiveZero a ha k) ^ 2 = 1 / (2 * (k : ℝ) + 1) ^ 2) ↔
      a = -1 / 2 := by
  constructor
  · intro hr
    have hT := edge_shape_hasSum ha
    have hR : HasSum (fun k : ℕ => (positiveZero a ha 0 / positiveZero a ha (k + 1)) ^ 2 /
        (1 - (positiveZero a ha 0 / positiveZero a ha (k + 1)) ^ 2)) (1 / 4) := by
      convert hasSum_inv_succ_mul_succ_succ.mul_left (1 / 4 : ℝ) using 1
      · funext k
        rw [hr (k + 1)]
        push_cast
        have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have h3 : (2 * ((k : ℝ) + 1) + 1) ^ 2 - 1 ≠ 0 := ne_of_gt (by nlinarith)
        rw [one_sub_div (by positivity)]
        field_simp
        ring
      · norm_num
    have := hT.unique hR
    linarith
  · rintro rfl k
    rw [positiveZero_neg_half ha 0, positiveZero_neg_half ha k]
    have hp : π ≠ 0 := pi_ne_zero
    have hk : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
    field_simp
    ring

open Chains.StringMeasure Chains.SineContinuum in
/-- The eigenvalues of the operator of the uniform measure `dp` are `1/((j+1)(j+2))`. -/
theorem canonical_levels (j : ℕ) :
    (bridgeCovarianceData canonicalBridgeMeasure).eigenvalue j =
      1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  rw [bridge_sorted_levels_eq, canonicalBridgeLegendre_spectral_list]
  simp only [canonicalBridgeLevel, canonicalBridgeDegree, Nat.cast_succ, one_div]
  ring_nf

open Chains.StringMeasure Chains.SineContinuum in
/-- The transformed Bessel edge levels `r_{j+2}/((1-r_{j+2})h_a)` are the eigenvalues of the
operator of the uniform measure exactly for `a = -1/2` (Lean index `j` is the printed `j+1`). -/
theorem edge_levels_canonical_iff {a : ℝ} (ha : -1 < a) :
    (∀ j : ℕ, (positiveZero a ha 0 / positiveZero a ha (j + 1)) ^ 2 /
        (1 - (positiveZero a ha 0 / positiveZero a ha (j + 1)) ^ 2) / ((a + 1) / 2) =
      (bridgeCovarianceData canonicalBridgeMeasure).eigenvalue j) ↔ a = -1 / 2 := by
  simp only [canonical_levels]
  set h : ℝ := (a + 1) / 2 with hhdef
  have hh : 0 < h := by rw [hhdef]; linarith
  constructor
  · intro hl
    set σ := sigma a ha with hσ
    have h0 : 0 < σ 0 := spectralZero_pos ha (sigma_mem ha 0)
    -- the squared zeros are quadratic in the index
    have hq (k : ℕ) : σ k = σ 0 * (1 + (k : ℝ) * ((k : ℝ) + 1) / h) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have e := hl j
      rw [ratio_transform ha (Nat.succ_ne_zero j)] at e
      have hlt : σ 0 < σ (j + 1) := sigma_strictMono ha (Nat.succ_pos j)
      have hne : σ (j + 1) - σ 0 ≠ 0 := by linarith
      have h1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((j : ℝ) + 2) ≠ 0 := by positivity
      rw [div_div, div_eq_div_iff (mul_ne_zero hne hh.ne') (mul_ne_zero h1 h2), one_mul] at e
      have hd : σ (j + 1) - σ 0 = σ 0 * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1)) / h := by
        rw [eq_div_iff hh.ne']
        push_cast
        linear_combination -e
      linear_combination hd
    have hg := sigma_gap_hasSum ha 1
    have hs : HasSum (fun k : ℕ => if k = 1 then (0 : ℝ) else 1 / (((k : ℝ) - 1) * ((k : ℝ) + 2)))
        (1 / 9) := by
      rw [← hasSum_nat_add_iff' 2]
      have hv : (1 / 9 : ℝ) - ∑ i ∈ Finset.range 2,
          (if i = 1 then (0 : ℝ) else 1 / (((i : ℝ) - 1) * ((i : ℝ) + 2))) = 11 / 18 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      rw [hv]
      convert hasSum_inv_succ_mul_add_four using 1
      funext j
      rw [ite_eq_right (by omega)]
      push_cast
      ring
    have hR := hs.mul_left (h + 2)
    have heq : (fun k : ℕ => if k = 1 then 0 else σ 1 / (σ k - σ 1)) =
        fun k : ℕ => (h + 2) * (if k = 1 then (0 : ℝ) else 1 / (((k : ℝ) - 1) * ((k : ℝ) + 2))) := by
      funext k
      split_ifs with hk
      · ring
      · rw [hq k, hq 1]
        have hk1 : (k : ℝ) - 1 ≠ 0 := by
          intro e; apply hk; exact_mod_cast (sub_eq_zero.mp e)
        have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
        push_cast
        have hden : σ 0 * (1 + (k : ℝ) * ((k : ℝ) + 1) / h) - σ 0 * (1 + 1 * (1 + 1) / h) =
            σ 0 * (((k : ℝ) - 1) * ((k : ℝ) + 2)) / h := by
          field_simp
          ring
        rw [hden]
        field_simp
        ring
    rw [heq] at hg
    have hu := hg.unique hR
    have h4 : h = 1 / 4 := by linarith
    rw [hhdef] at h4
    linarith
  · rintro rfl j
    rw [hhdef, positiveZero_neg_half ha 0, positiveZero_neg_half ha (j + 1)]
    have hp : π ≠ 0 := pi_ne_zero
    push_cast
    have h1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((j : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((j : ℝ) + 1 + 1 / 2) ≠ 0 := by positivity
    have h4 : (((j : ℝ) + 1 + 1 / 2) * π) ^ 2 - (1 / 2 * π) ^ 2 ≠ 0 := by
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hlt : 1 / 2 * π < ((j : ℝ) + 1 + 1 / 2) * π := by nlinarith [pi_pos]
      have := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
      exact (sub_pos.mpr this).ne'
    have h5 : (8 + (j : ℝ) * 12 + (j : ℝ) ^ 2 * 4) ≠ 0 := by positivity
    rw [div_pow, one_sub_div (by positivity)]
    field_simp
    ring_nf
    field_simp
    ring

/-- The limits of the edge ratios of `P_n^{(a,b)}` are `(2k-1)^{-2}` for all `k` exactly for
`a = -1/2`. -/
theorem edge_ratio_limit_exceptional {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    (∀ k : ℕ, Tendsto (fun n : ℕ => if hk : k < n then
        (1 - (Jacobi.nodes a b ha hb n).value ⟨0, by omega⟩) /
          (1 - (Jacobi.nodes a b ha hb n).value ⟨k, hk⟩) else 0)
      atTop (𝓝 (1 / (2 * (k : ℝ) + 1) ^ 2))) ↔ a = -1 / 2 := by
  rw [← edge_ratio_exceptional ha]
  constructor
  · intro h k
    exact tendsto_nhds_unique (edge_ratio_tendsto ha hb k) (h k)
  · intro h k
    rw [← h k]
    exact edge_ratio_tendsto ha hb k

open Chains.StringMeasure Chains.SineContinuum MeasureTheory in
/-- The transformed Bessel edge spectrum of exponent `a`: its shape is `h_a = (a+1)/2`, its levels
are the eigenvalues of the operator of the uniform measure exactly for `a = -1/2`, and for
`a ≠ -1/2` no probability measure with these levels is the uniform measure. -/
theorem changed_canonical_measure {a : ℝ} (ha : -1 < a) :
    let r (k : ℕ) := (positiveZero a ha 0 / positiveZero a ha k) ^ 2
    let h := ∑' k, r (k + 1) / (1 - r (k + 1))
    HasSum (fun k => r (k + 1) / (1 - r (k + 1))) ((a + 1) / 2) ∧ h = (a + 1) / 2 ∧
    ((∀ j, r (j + 1) / (1 - r (j + 1)) / h =
        (bridgeCovarianceData canonicalBridgeMeasure).eigenvalue j) ↔ a = -1 / 2) ∧
    (a ≠ -1 / 2 → ∀ (θ : Measure UnitPoint) [IsProbabilityMeasure θ],
      (∀ j, (bridgeCovarianceData θ).eigenvalue j = r (j + 1) / (1 - r (j + 1)) / h) →
        θ ≠ canonicalBridgeMeasure) := by
  intro r h
  have hS := edge_shape_hasSum ha
  have hh : h = (a + 1) / 2 := hS.tsum_eq
  have hiff := edge_levels_canonical_iff ha
  rw [← hh] at hiff
  refine ⟨hS, hh, hiff, ?_⟩
  intro hne θ _ hθ hEq
  subst hEq
  exact hne (hiff.mp fun j => (hθ j).symm)

end
end PersymmetricExtremals.Bessel
