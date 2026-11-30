import PersymmetricExtremals.Jacobi.SpectralLimit
import PersymmetricExtremals.Jacobi.EdgeGapSum

/-! The gap sums of the squared Bessel zeros: for every `m`,
`∑_{k ≠ m} σ_m/(σ_k - σ_m) = (a+1)/2`, where `σ_k = j_{a,k+1}^2`. The finite gap sum of the
Jacobi zeros has this limit, and the `ℓ¹` convergence of the scaled Jacobi spectra passes the
limit through the sum.
-/
namespace PersymmetricExtremals.Bessel
noncomputable section
open Filter Set
open scoped Topology BigOperators

/-- Convergence of sums under `ℓ¹` convergence of the terms. -/
theorem tendsto_tsum_of_l1 {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (hf : ∀ n, Summable (f n))
    (hg : Summable g) (h : Tendsto (fun n => ∑' k, |f n k - g k|) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' k, f n k) atTop (𝓝 (∑' k, g k)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [← (hf n).tsum_sub hg, Real.norm_eq_abs]
  have hs : Summable (fun k => |f n k - g k|) := ((hf n).sub hg).abs
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun k => f n k - g k)
    (by simpa only [Real.norm_eq_abs] using hs)

/-- The gap terms of a spectral sequence at the index `m`. -/
def gapTerm (l : ℕ → ℝ) (m k : ℕ) : ℝ := if k = m then 0 else l k / (l m - l k)

/-- A positive lower bound for the distances `|l m - l k|`, `k ≠ m`, of a strictly
decreasing sequence. -/
def gapWidth (l : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then l 0 - l 1 else min (l m - l (m + 1)) (l (m - 1) - l m)

theorem gapWidth_pos {l : ℕ → ℝ} (hl : StrictAnti l) (m : ℕ) : 0 < gapWidth l m := by
  unfold gapWidth
  split_ifs with hm
  · exact sub_pos.mpr (hl (by norm_num))
  · exact lt_min (sub_pos.mpr (hl (Nat.lt_succ_self m))) (sub_pos.mpr (hl (by omega)))

/-- For an antitone sequence whose neighbor gaps at `m` dominate `w`, every distance
`|l m - l k|`, `k ≠ m`, dominates `w`. -/
theorem gap_lower {l : ℕ → ℝ} (hl : Antitone l) {m : ℕ} {w : ℝ}
    (hup : w ≤ l m - l (m + 1)) (hdown : 0 < m → w ≤ l (m - 1) - l m) {k : ℕ} (hk : k ≠ m) :
    w ≤ |l m - l k| := by
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have h1 : l (m - 1) ≤ l k := hl (by omega)
    have h2 := hdown (by omega)
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hl (show m - 1 ≤ m by omega)])]
    linarith
  · have h1 : l k ≤ l (m + 1) := hl (by omega)
    rw [abs_of_nonneg (by linarith [hl (show m ≤ m + 1 by omega)])]
    linarith

theorem gapWidth_le {l : ℕ → ℝ} (hl : StrictAnti l) {m k : ℕ} (hk : k ≠ m) :
    gapWidth l m ≤ |l m - l k| := by
  apply gap_lower hl.antitone _ _ hk
  · unfold gapWidth
    split_ifs with hm
    · subst hm; exact le_rfl
    · exact min_le_left _ _
  · intro hm
    unfold gapWidth
    rw [ite_eq_right (by omega)]
    exact min_le_right _ _

/-- The termwise estimate for gap terms of two sequences with separated neighbors. -/
theorem gapTerm_sub_le {l L : ℕ → ℝ} {m k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hl : 0 ≤ l k) (hlm : 0 ≤ l m)
    (hB : δ ≤ |l m - l k| ∨ k = m) (hA : δ / 2 ≤ |L m - L k| ∨ k = m) :
    |gapTerm L m k - gapTerm l m k| ≤
      2 / δ ^ 2 * (l m * |L k - l k| + l k * |l m - L m|) := by
  unfold gapTerm
  by_cases hk : k = m
  · simp only [ite_eq_left hk, sub_self, abs_zero]
    positivity
  simp only [ite_eq_right hk]
  have hB' := hB.resolve_right hk
  have hA' := hA.resolve_right hk
  have hBpos : 0 < |l m - l k| := lt_of_lt_of_le hδ hB'
  have hApos : 0 < |L m - L k| := lt_of_lt_of_le (half_pos hδ) hA'
  have hB0 : l m - l k ≠ 0 := abs_pos.mp hBpos
  have hA0 : L m - L k ≠ 0 := abs_pos.mp hApos
  have he : L k / (L m - L k) - l k / (l m - l k) =
      (l m * (L k - l k) + l k * (l m - L m)) / ((L m - L k) * (l m - l k)) := by
    field_simp
    ring
  rw [he, abs_div, abs_mul]
  have hnum : |l m * (L k - l k) + l k * (l m - L m)| ≤ l m * |L k - l k| + l k * |l m - L m| := by
    calc _ ≤ |l m * (L k - l k)| + |l k * (l m - L m)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hlm, abs_of_nonneg hl]
  have hden : δ ^ 2 / 2 ≤ |L m - L k| * |l m - l k| := by
    have := mul_le_mul hA' hB' hδ.le hApos.le
    nlinarith
  have hnn : 0 ≤ l m * |L k - l k| + l k * |l m - L m| := by positivity
  calc _ ≤ (l m * |L k - l k| + l k * |l m - L m|) / (δ ^ 2 / 2) :=
        div_le_div₀ hnn hnum (by positivity) hden
    _ = _ := by field_simp

section Jacobi

open PersymmetricExtremals.Jacobi

variable {a b : ℝ} (ha : -1 < a) (hb : -1 < b)

/-- The finite gap sum of the padded scaled Jacobi spectrum at `m`, for degrees `n > m`. -/
theorem finite_gapTerm_tsum (m : ℕ) {n : ℕ} (hn : m < n) :
    (∑' k, gapTerm (finiteLambdaAt a b ha hb n) m k) =
      (a + 1 - (a + b + 2) * (finiteSigmaAt a b ha hb n m / (4 * (n : ℝ) ^ 2))) /
        (2 * (1 - finiteSigmaAt a b ha hb n m / (4 * (n : ℝ) ^ 2))) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hfin : (∑' k, gapTerm (finiteLambdaAt a b ha hb n) m k) =
      ∑ k ∈ Finset.range n, gapTerm (finiteLambdaAt a b ha hb n) m k := by
    apply tsum_eq_sum
    intro k hk
    have hk' : n ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    unfold gapTerm
    rw [finiteLambdaAt_zero ha hb hk', zero_div, ite_self]
  let mm : Fin n := ⟨m, hn⟩
  let t := shiftedRoots a b ha hb n
  have hT : finiteSigmaAt a b ha hb n m / (4 * (n : ℝ) ^ 2) = t mm := by
    rw [finiteSigmaAt_eq ha hb hn, finiteSigma]
    field_simp
    rfl
  rw [hfin, ← Fin.sum_univ_eq_sum_range (fun k => gapTerm (finiteLambdaAt a b ha hb n) m k) n,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ mm), hT, ← shifted_gap_sum ha hb mm]
  have hzero : gapTerm (finiteLambdaAt a b ha hb n) m mm.val = 0 := by
    simp [gapTerm, mm]
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k.val ≠ m := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
  have hkm' : k ≠ mm := (Finset.mem_erase.mp hk).1
  unfold gapTerm
  rw [ite_eq_right hkm, finiteLambdaAt_eq ha hb k.isLt, finiteLambdaAt_eq ha hb hn]
  simp only [finiteLambda, finiteSigma]
  have htk : 0 < t k := (shiftedRoots_properties ha hb k).2.1
  have htm : 0 < t mm := (shiftedRoots_properties ha hb mm).2.1
  have hne : t k - t mm ≠ 0 := sub_ne_zero.mpr fun h =>
    hkm' ((shiftedRoots a b ha hb n).injective h)
  have hne' : t mm - t k ≠ 0 := fun h => hne (by linarith)
  change 2 / (4 * (n : ℝ) ^ 2 * t k) /
      (2 / (4 * (n : ℝ) ^ 2 * t mm) - 2 / (4 * (n : ℝ) ^ 2 * t k)) = t mm / (t k - t mm)
  field_simp

/-- The finite gap sums at `m` tend to `(a+1)/2`. -/
theorem finite_gapTerm_tsum_tendsto (m : ℕ) :
    Tendsto (fun n : ℕ => ∑' k, gapTerm (finiteLambdaAt a b ha hb n) m k) atTop
      (𝓝 ((a + 1) / 2)) := by
  have hT : Tendsto (fun n : ℕ => finiteSigmaAt a b ha hb n m / (4 * (n : ℝ) ^ 2)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (4 * (n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      apply tendsto_inv_atTop_zero.comp
      apply Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
      exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, zero_mul, mul_zero] using
      (finiteSigmaAt_tendsto ha hb m).mul h1
  have hF : Tendsto (fun n : ℕ =>
      (a + 1 - (a + b + 2) * (finiteSigmaAt a b ha hb n m / (4 * (n : ℝ) ^ 2))) /
        (2 * (1 - finiteSigmaAt a b ha hb n m / (4 * (n : ℝ) ^ 2)))) atTop
      (𝓝 ((a + 1 - (a + b + 2) * 0) / (2 * (1 - 0)))) := by
    apply Tendsto.div
    · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hT)
    · exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hT)
    · norm_num
  rw [show (a + 1 - (a + b + 2) * 0) / (2 * (1 - 0)) = (a + 1) / 2 by ring] at hF
  refine hF.congr' ?_
  filter_upwards [eventually_gt_atTop m] with n hn
  exact (finite_gapTerm_tsum ha hb m hn).symm

/-- The finite gap terms converge in `ℓ¹` to the Bessel gap terms. -/
theorem gapTerm_l1_tendsto (m : ℕ) :
    Tendsto (fun n : ℕ => ∑' k,
      |gapTerm (finiteLambdaAt a b ha hb n) m k - gapTerm (edgeValue a ha) m k|) atTop (𝓝 0) := by
  set l := edgeValue a ha with hl_def
  set δ := gapWidth l m
  have hl := (edgeValue_properties ha)
  have hδ : 0 < δ := gapWidth_pos hl.2 m
  have hls := edgeValue_summable ha
  have hup : ∀ᶠ n : ℕ in atTop, δ / 2 ≤ finiteLambdaAt a b ha hb n m -
      finiteLambdaAt a b ha hb n (m + 1) := by
    have hlim := (finiteLambdaAt_tendsto ha hb m).sub (finiteLambdaAt_tendsto ha hb (m + 1))
    have hgap : δ / 2 < l m - l (m + 1) := by
      have : δ ≤ |l m - l (m + 1)| := gapWidth_le hl.2 (by omega)
      rw [abs_of_pos (sub_pos.mpr (hl.2 (Nat.lt_succ_self m)))] at this
      linarith
    exact (hlim.eventually (lt_mem_nhds hgap)).mono fun n h => h.le
  have hdown : ∀ᶠ n : ℕ in atTop, 0 < m → δ / 2 ≤ finiteLambdaAt a b ha hb n (m - 1) -
      finiteLambdaAt a b ha hb n m := by
    by_cases hm : m = 0
    · exact Eventually.of_forall fun _ h => absurd hm (by omega)
    · have hlim := (finiteLambdaAt_tendsto ha hb (m - 1)).sub (finiteLambdaAt_tendsto ha hb m)
      have hgap : δ / 2 < l (m - 1) - l m := by
        have : δ ≤ |l m - l (m - 1)| := gapWidth_le hl.2 (by omega)
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hl.2 (by omega)))] at this
        linarith
      exact (hlim.eventually (lt_mem_nhds hgap)).mono fun n h _ => h.le
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ k,
      |gapTerm (finiteLambdaAt a b ha hb n) m k - gapTerm l m k| ≤
        2 / δ ^ 2 * (l m * |finiteLambdaAt a b ha hb n k - l k| +
          l k * |l m - finiteLambdaAt a b ha hb n m|) := by
    filter_upwards [hup, hdown] with n hu hd k
    by_cases hk : k = m
    · exact gapTerm_sub_le hδ (hl.1 k).le (hl.1 m).le (Or.inr hk) (Or.inr hk)
    · exact gapTerm_sub_le hδ (hl.1 k).le (hl.1 m).le (Or.inl (gapWidth_le hl.2 hk))
        (Or.inl (gap_lower (finiteLambdaAt_antitone ha hb n) hu hd hk))
  have hS (n : ℕ) : Summable (fun k => |finiteLambdaAt a b ha hb n k - l k|) :=
    ((finiteLambdaAt_summable ha hb n).sub hls).abs
  have hR (n : ℕ) : Summable (fun k => 2 / δ ^ 2 * (l m * |finiteLambdaAt a b ha hb n k - l k| +
      l k * |l m - finiteLambdaAt a b ha hb n m|)) :=
    (((hS n).mul_left (l m)).add (hls.mul_right _)).mul_left _
  have hRt : Tendsto (fun n : ℕ => ∑' k, 2 / δ ^ 2 * (l m * |finiteLambdaAt a b ha hb n k - l k| +
      l k * |l m - finiteLambdaAt a b ha hb n m|)) atTop (𝓝 0) := by
    have he (n : ℕ) : (∑' k, 2 / δ ^ 2 * (l m * |finiteLambdaAt a b ha hb n k - l k| +
        l k * |l m - finiteLambdaAt a b ha hb n m|)) =
        2 / δ ^ 2 * (l m * ∑' k, |finiteLambdaAt a b ha hb n k - l k| +
          (∑' k, l k) * |l m - finiteLambdaAt a b ha hb n m|) := by
      rw [tsum_mul_left, ((hS n).mul_left (l m)).tsum_add (hls.mul_right _), tsum_mul_left,
        tsum_mul_right]
    simp_rw [he]
    have h1 := finiteLambdaAt_l1_tendsto ha hb
    rw [← hl_def] at h1
    have h2 : Tendsto (fun n : ℕ => |l m - finiteLambdaAt a b ha hb n m|) atTop (𝓝 0) := by
      have h := ((finiteLambdaAt_tendsto ha hb m).const_sub (l m)).abs
      rwa [show l m - edgeValue a ha m = 0 from sub_self (l m), abs_zero] at h
    have := ((h1.const_mul (l m)).add (h2.const_mul (∑' k, l k))).const_mul (2 / δ ^ 2)
    simpa only [mul_zero, add_zero] using this
  refine squeeze_zero' (Eventually.of_forall fun n => tsum_nonneg fun k => abs_nonneg _) ?_ hRt
  filter_upwards [hbound] with n hn
  exact Summable.tsum_le_tsum hn
    ((hR n).of_nonneg_of_le (fun k => abs_nonneg _) hn) (hR n)

end Jacobi

/-- The Bessel gap terms are summable. -/
theorem gapTerm_summable {a : ℝ} (ha : -1 < a) (m : ℕ) :
    Summable (gapTerm (edgeValue a ha) m) := by
  have hl := edgeValue_properties ha
  have hδ := gapWidth_pos hl.2 m
  refine Summable.of_norm_bounded ((edgeValue_summable ha).div_const (gapWidth (edgeValue a ha) m))
    fun k => ?_
  unfold gapTerm
  split_ifs with hk
  · simp only [norm_zero]
    exact div_nonneg (hl.1 k).le hδ.le
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (hl.1 k)]
    exact div_le_div_of_nonneg_left (hl.1 k).le hδ (gapWidth_le hl.2 hk)

/-- The gap sum of the edge values: `∑_{k ≠ m} λ_k/(λ_m - λ_k) = (a+1)/2`. -/
theorem edgeValue_gap_hasSum {a : ℝ} (ha : -1 < a) (m : ℕ) :
    HasSum (gapTerm (edgeValue a ha) m) ((a + 1) / 2) := by
  have hb : (-1 : ℝ) < 0 := by norm_num
  have hfs (n : ℕ) : Summable (gapTerm (Jacobi.finiteLambdaAt a 0 ha hb n) m) := by
    apply summable_of_ne_finset_zero (s := Finset.range n)
    intro k hk
    have hk' : n ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    unfold gapTerm
    rw [Jacobi.finiteLambdaAt_zero ha hb hk', zero_div, ite_self]
  have h := tendsto_tsum_of_l1 hfs (gapTerm_summable ha m) (gapTerm_l1_tendsto ha hb m)
  have hv := tendsto_nhds_unique h (finite_gapTerm_tsum_tendsto ha hb m)
  rw [← hv]
  exact (gapTerm_summable ha m).hasSum

/-- The gap sums of the squared Bessel zeros:
`∑_{k ≠ m} σ_m/(σ_k - σ_m) = (a+1)/2` for every `m`. -/
theorem sigma_gap_hasSum {a : ℝ} (ha : -1 < a) (m : ℕ) :
    HasSum (fun k => if k = m then 0 else sigma a ha m / (sigma a ha k - sigma a ha m))
      ((a + 1) / 2) := by
  convert edgeValue_gap_hasSum ha m using 1
  funext k
  unfold gapTerm edgeValue
  split_ifs with hk
  · rfl
  · have hk0 := spectralZero_pos ha (sigma_mem ha k)
    have hm0 := spectralZero_pos ha (sigma_mem ha m)
    have hne : sigma a ha k - sigma a ha m ≠ 0 :=
      sub_ne_zero.mpr fun h => hk ((sigma_strictMono ha).injective h)
    have hne' : sigma a ha m - sigma a ha k ≠ 0 := fun h => hne (by linarith)
    field_simp

end
end PersymmetricExtremals.Bessel
