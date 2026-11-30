import PersymmetricExtremals.Jacobi.OrderedZeroLimit
import PersymmetricExtremals.Bessel.EdgeSequence
import PersymmetricExtremals.Jacobi.EdgeZeroBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! The Bessel limit of the edge ratios of the Jacobi zeros. For `P_n^{(a,b)}` the ratios
`(1-ζ_{n,1})/(1-ζ_{n,k})` tend to `(j_{a,1}/j_{a,k})^2`. For `a = b = -1/2` the zeros are
`cos((k-1/2)π/n)`, which identifies `j_{-1/2,k} = (k-1/2)π`. The Bessel function is the
series of DLMF 10.2.2.
-/
namespace PersymmetricExtremals.Bessel
noncomputable section
open Filter Set Real
open scoped Topology BigOperators Nat

/-- The positive-axis Bessel function is the series of DLMF 10.2.2:
`J_a(x) = (x/2)^a ∑_m (-x^2/4)^m/(m! Γ(a+m+1))`. -/
theorem cylindrical_hasSum {a : ℝ} (ha : -1 < a) {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℕ => (x / 2) ^ a * ((-(x ^ 2 / 4)) ^ m / (m ! * Real.Gamma (a + m + 1))))
      (cylindrical a x) := by
  have hG : Real.Gamma (a + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h := (Complex.hasSum_re (normalized_hasSum (a : ℂ) ((x ^ 2 : ℝ) : ℂ))).mul_left
    ((x / 2) ^ a / Real.Gamma (a + 1))
  unfold cylindrical realNormalized
  convert h using 1
  funext m
  rw [coefficient_formula]
  have hc : Complex.Gamma ((a : ℂ) + 1) * (-1 / 4 : ℂ) ^ m /
      ((m ! : ℂ) * Complex.Gamma ((a : ℂ) + 1 + m)) * ((x ^ 2 : ℝ) : ℂ) ^ m =
      ((Real.Gamma (a + 1) * (-1 / 4 : ℝ) ^ m / ((m ! : ℝ) * Real.Gamma (a + 1 + m)) *
        (x ^ 2) ^ m : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
    push_cast
    ring_nf
  rw [hc, Complex.ofReal_re]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hG' : Real.Gamma (a + m + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [show a + 1 + (m : ℝ) = a + m + 1 by ring]
  field_simp
  ring

/-- The positive zeros of `J_a` are enumerated by `positiveZero`, in increasing order. -/
theorem positiveZero_enumeration {a : ℝ} (ha : -1 < a) :
    StrictMono (positiveZero a ha) ∧
      (∀ k, 0 < positiveZero a ha k ∧ cylindrical a (positiveZero a ha k) = 0) ∧
      ∀ x, 0 < x → cylindrical a x = 0 → ∃ k, positiveZero a ha k = x :=
  ⟨positiveZero_strictMono ha, fun k => ⟨(positiveZero_properties ha k).1, positiveZero_is_zero ha k⟩,
    fun _ hx hz => positiveZero_exhaustive ha hx hz⟩

/-- Mehler--Heine at the zeros: `2n^2(1-ζ_{n,k+1}) → j_{a,k+1}^2` for each fixed `k`. -/
theorem mehler_heine_zeros {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (k : ℕ) :
    Tendsto (fun n : ℕ => if hk : k < n then
        2 * (n : ℝ) ^ 2 * (1 - (Jacobi.nodes a b ha hb n).value ⟨k, hk⟩) else 0)
      atTop (𝓝 (positiveZero a ha k ^ 2)) := by
  rw [(positiveZero_properties ha k).2]
  refine (Jacobi.finiteSigmaAt_tendsto ha hb k).congr fun n => ?_
  unfold Jacobi.finiteSigmaAt
  split_ifs with hk
  · exact Jacobi.finiteSigma_node ha hb _
  · rfl

/-- The squared ratio of Bessel zeros is the ratio of the squared zeros. -/
theorem positiveZero_ratio_sq {a : ℝ} (ha : -1 < a) (k : ℕ) :
    (positiveZero a ha 0 / positiveZero a ha k) ^ 2 = sigma a ha 0 / sigma a ha k := by
  rw [div_pow, (positiveZero_properties ha 0).2, (positiveZero_properties ha k).2]

/-- The edge ratios of the Jacobi zeros tend to the squared ratios of the Bessel zeros:
`(1-ζ_{n,1})/(1-ζ_{n,k+1}) → (j_{a,1}/j_{a,k+1})^2`. -/
theorem edge_ratio_tendsto {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (k : ℕ) :
    Tendsto (fun n : ℕ => if hk : k < n then
        (1 - (Jacobi.nodes a b ha hb n).value ⟨0, by omega⟩) /
          (1 - (Jacobi.nodes a b ha hb n).value ⟨k, hk⟩) else 0)
      atTop (𝓝 ((positiveZero a ha 0 / positiveZero a ha k) ^ 2)) := by
  rw [positiveZero_ratio_sq]
  have hk0 := spectralZero_pos ha (sigma_mem ha k)
  have h := (Jacobi.finiteSigmaAt_tendsto ha hb 0).div (Jacobi.finiteSigmaAt_tendsto ha hb k) hk0.ne'
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [Pi.div_apply, dite_eq_left hn, Jacobi.finiteSigmaAt_eq ha hb (by omega : 0 < n),
    Jacobi.finiteSigmaAt_eq ha hb hn, Jacobi.finiteSigma_node, Jacobi.finiteSigma_node]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [mul_div_mul_left _ _ (by positivity)]

/-- For `a = b = -1/2` the Jacobi zeros are the Chebyshev nodes `cos((k+1/2)π/n)`. -/
theorem chebyshev_nodes {n : ℕ} (i : Fin n) :
    (Jacobi.nodes (-1 / 2) (-1 / 2) (by norm_num) (by norm_num) n).value i =
      cos (((i : ℝ) + 1 / 2) * π / n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  have hβ : (-1 : ℝ) < -1 / 2 := by norm_num
  have he := edgeAngle_error hβ m i
  have hc : |1 / 4 - (-1 / 2 : ℝ) ^ 2| = 0 := by norm_num
  rw [hc, zero_div, zero_mul, abs_nonpos_iff, sub_eq_zero] at he
  have hcos := (edgeAngle_properties hβ i).2
  rw [he] at hcos
  have hnodes : (Jacobi.nodes (-1 / 2) (-1 / 2) (by norm_num) (by norm_num) (m + 1)).value i =
      (articleNodes (-1 / 2) hβ (m + 1)).value i := rfl
  rw [hnodes, ← hcos]
  unfold modelAngle shiftedSize
  norm_num

/-- The squared Bessel zeros of order `-1/2` are `((k+1/2)π)^2`. -/
theorem sigma_neg_half (ha : (-1 : ℝ) < -1 / 2) (k : ℕ) :
    sigma (-1 / 2) ha k = (((k : ℝ) + 1 / 2) * π) ^ 2 := by
  have hb : (-1 : ℝ) < -1 / 2 := by norm_num
  set c : ℝ := ((k : ℝ) + 1 / 2) * π with hcdef
  have hcne : c ≠ 0 := by rw [hcdef]; positivity
  have hlim := Jacobi.finiteSigmaAt_tendsto ha hb k
  have hy : Tendsto (fun n : ℕ => c / (2 * (n : ℝ))) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hs := (continuous_sinc.tendsto 0).comp hy
  rw [sinc_zero] at hs
  have hmodel : Tendsto (fun n : ℕ => c ^ 2 * sinc (c / (2 * (n : ℝ))) ^ 2) atTop
      (𝓝 (c ^ 2 * 1 ^ 2)) := tendsto_const_nhds.mul (hs.pow 2)
  rw [one_pow, mul_one] at hmodel
  refine tendsto_nhds_unique hlim (hmodel.congr' ?_)
  filter_upwards [eventually_gt_atTop k] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc0 : c / (2 * (n : ℝ)) ≠ 0 := by positivity
  rw [Jacobi.finiteSigmaAt_eq ha hb hn, Jacobi.finiteSigma_node]
  change c ^ 2 * sinc (c / (2 * (n : ℝ))) ^ 2 =
    2 * (n : ℝ) ^ 2 * (1 - (Jacobi.nodes (-1 / 2) (-1 / 2) (by norm_num) (by norm_num) n).value
      ⟨k, hn⟩)
  rw [chebyshev_nodes, sinc_of_ne_zero hc0]
  have hcos : cos (((k : ℝ) + 1 / 2) * π / n) = 1 - 2 * sin (c / (2 * (n : ℝ))) ^ 2 := by
    rw [show ((k : ℝ) + 1 / 2) * π / n = 2 * (c / (2 * (n : ℝ))) by rw [hcdef]; ring, cos_two_mul,
      sin_sq]
    ring
  rw [hcos]
  field_simp
  ring

/-- The positive zeros of `J_{-1/2}` are `(k+1/2)π`. -/
theorem positiveZero_neg_half (ha : (-1 : ℝ) < -1 / 2) (k : ℕ) :
    positiveZero (-1 / 2) ha k = ((k : ℝ) + 1 / 2) * π := by
  rw [positiveZero, sigma_neg_half ha k, Real.sqrt_sq (by positivity)]

end
end PersymmetricExtremals.Bessel
