import PersymmetricExtremals.Chains.SineContinuum.AxisLegendreMode
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace PersymmetricExtremals.Chains.SineContinuum

open Set MeasureTheory Real
open scoped Interval

noncomputable section

private theorem legendre_three (t : ℝ) : legendre 3 t = (5*t^3 - 3*t)/2 := by
  norm_num [legendre, shifted, Polynomial.shiftedLegendre, Finset.sum_range_succ, Nat.choose]
  ring

private theorem legendre_four (t : ℝ) : legendre 4 t = (35*t^4 - 30*t^2 + 3)/8 := by
  norm_num [legendre, shifted, Polynomial.shiftedLegendre, Finset.sum_range_succ, Nat.choose]
  ring

private theorem denom_pos {x t : ℝ} (hx : 1 < x) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < x^2-t^2 := by
  have h := sq_le_sq₀ ht.1 (by norm_num : (0:ℝ) ≤ 1) |>.mpr ht.2
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne'), h]

private theorem half_resolvent {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} (hx : 1 < x) :
    (∫ t in (-1:ℝ)..1, f t / (x-t)) =
      ∫ t in (0:ℝ)..1, f t / (x-t) + f (-t) / (x+t) := by
  let g (t : ℝ) := f t / (x-t)
  have hg : ContinuousOn g (Icc (-1:ℝ) 1) :=
    hf.continuousOn.div (by fun_prop) fun t ht => sub_ne_zero.mpr (ht.2.trans_lt hx).ne'
  have h₁ : IntervalIntegrable g volume (-1:ℝ) 0 :=
    (hg.mono (Icc_subset_Icc_right (show (0:ℝ) ≤ 1 by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have h₂ : IntervalIntegrable g volume (0:ℝ) 1 :=
    (hg.mono (Icc_subset_Icc_left (show (-1:ℝ) ≤ 0 by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have hneg : (∫ t in (0:ℝ)..1, g (-t)) = ∫ t in (-1:ℝ)..0, g t := by
    simpa only [neg_zero] using intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) g
  have hi : IntervalIntegrable (fun t => g (-t)) volume (0:ℝ) 1 := by
    have hc : ContinuousOn (fun t => g (-t)) (Icc (0:ℝ) 1) := hg.comp
      (continuous_neg.continuousOn) (fun t ht => ⟨neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans zero_le_one⟩)
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  have he := (intervalIntegral.integral_add_adjacent_intervals h₁ h₂).symm
  calc
    _ = (∫ t in (-1:ℝ)..0, g t) + ∫ t in (0:ℝ)..1, g t := he
    _ = (∫ t in (0:ℝ)..1, g t + g (-t)) := by rw [intervalIntegral.integral_add h₂ hi, hneg, add_comm]
    _ = _ := by congr 1; funext t; simp [g, sub_neg_eq_add]

private theorem resolvent_ibp {x : ℝ} (hx : 1 < x) (k : ℕ)
    (A A' : ℝ → ℝ) (hA : ∀ t, HasDerivAt A (A' t) t) (hA' : Continuous A')
    (hA0 : A 0 = 0) (hA1 : A 1 = 0) :
    (∫ t in (0:ℝ)..1, A' t / (x^2-t^2)^k) =
      ∫ t in (0:ℝ)..1, -A t * (2*(k:ℝ)*t) / (x^2-t^2)^(k+1) := by
  let v (t : ℝ) := 1 / (x^2-t^2)^k
  let v' (t : ℝ) := 2 * (k:ℝ) * t / (x^2-t^2)^(k+1)
  have hcc : [[(0:ℝ),1]] = Icc 0 1 := uIcc_of_le zero_le_one
  have hc (j : ℕ) : ContinuousOn (fun t : ℝ => (x^2-t^2)^j) (Icc 0 1) := by fun_prop
  have hv : ContinuousOn v (Icc 0 1) :=
    continuousOn_const.div (hc _) fun _ ht => pow_ne_zero _ (denom_pos hx ht).ne'
  have hv' : ContinuousOn v' (Icc 0 1) :=
    (by fun_prop : ContinuousOn (fun t : ℝ => 2 * (k:ℝ) * t) (Icc 0 1)).div (hc _)
      fun _ ht => pow_ne_zero _ (denom_pos hx ht).ne'
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt v (v' t) t := by
    have hp := denom_pos hx ht
    have h := (hasDerivAt_zpow (-(k:ℤ)) (x^2-t^2) (Or.inl hp.ne')).comp t
      ((hasDerivAt_const t (x^2)).sub ((hasDerivAt_id t).pow 2))
    have he : -(k:ℤ)-1 = -((k+1:ℕ):ℤ) := by push_cast; ring
    simp only [he, Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast, id_eq] at h
    convert h using 1
    · funext t
      simp [v, one_div, Pi.pow_apply]
    · dsimp [v']
      norm_num
      ring
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := v) (v := A) (u' := v') (v' := A')
    (a := (0:ℝ)) (b := 1) (fun t ht => hd t (hcc ▸ ht)) (fun t _ => hA t)
    (hv'.intervalIntegrable_of_Icc zero_le_one) (hA'.intervalIntegrable 0 1)
  simp only [hA0, hA1, mul_zero, sub_self, zero_sub] at h
  calc
    _ = (∫ t in (0:ℝ)..1, v t * A' t) := by congr 1; funext t; dsimp [v]; ring
    _ = -(∫ t in (0:ℝ)..1, v' t * A t) := h
    _ = _ := by rw [← intervalIntegral.integral_neg]; congr 1; funext t; dsimp [v']; ring

private theorem half_resolvent_three {x : ℝ} (hx : 1 < x) :
    realLegendreQ 3 x = ∫ t in (0:ℝ)..1, ((5*t^4-3*t^2)/2)/(x^2-t^2) := by
  have hc : Continuous (legendre 3) := continuous_iff_continuousAt.mpr
    fun t => (legendre_derivative 3 t).continuousAt
  rw [realLegendreQ_formula, half_resolvent hc hx, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have ht₁ : x - t ≠ 0 := sub_ne_zero.mpr (ht.2.trans_lt hx).ne'
  have ht₂ : x + t ≠ 0 := (by linarith [ht.1] : 0 < x + t).ne'
  simp only [legendre_three]
  field_simp [ht₁, ht₂, (denom_pos hx ht).ne']
  ring

private theorem half_resolvent_four {x : ℝ} (hx : 1 < x) :
    realLegendreQ 4 x = x * ∫ t in (0:ℝ)..1, legendre 4 t/(x^2-t^2) := by
  have hc : Continuous (legendre 4) := continuous_iff_continuousAt.mpr
    fun t => (legendre_derivative 4 t).continuousAt
  rw [realLegendreQ_formula, half_resolvent hc hx, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have ht₁ : x - t ≠ 0 := sub_ne_zero.mpr (ht.2.trans_lt hx).ne'
  have ht₂ : x + t ≠ 0 := (by linarith [ht.1] : 0 < x + t).ne'
  simp only [legendre_four]
  field_simp [ht₁, ht₂, (denom_pos hx ht).ne']
  ring

/-- A positive integral for the Neumann function of order three. -/
theorem realLegendreQ_three_integral {x : ℝ} (hx : 1 < x) :
    realLegendreQ 3 x = ∫ t in (0:ℝ)..1, (1-t^2)*t^4/(x^2-t^2)^2 := by
  let A (t : ℝ) := -(1-t^2)*t^3/2
  let A' (t : ℝ) := (5*t^4-3*t^2)/2
  have hd (t : ℝ) : HasDerivAt A (A' t) t := by
    have h := (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)).neg.mul
      ((hasDerivAt_id t).pow 3)).div_const 2
    change HasDerivAt A _ t at h
    apply h.congr_deriv
    dsimp [A']
    ring
  rw [half_resolvent_three hx]
  simpa only [pow_one] using (resolvent_ibp hx 1 A A' hd (by fun_prop) (by norm_num [A]) (by norm_num [A])).trans
    (intervalIntegral.integral_congr fun t _ => by dsimp [A]; ring)

private theorem realLegendreQ_four_integral {x : ℝ} (hx : 1 < x) :
    realLegendreQ 4 x = x * ∫ t in (0:ℝ)..1, (1-t^2)^2*t^4/(x^2-t^2)^3 := by
  let A (t : ℝ) := t*(1-t^2)*(3-7*t^2)/8
  let B (t : ℝ) := -t^3*(1-t^2)^2/4
  let B' (t : ℝ) := -t^2*(1-t^2)*(3-7*t^2)/4
  have hA' (t : ℝ) : HasDerivAt A (legendre 4 t) t := by
    rw [legendre_four]
    have h₁ := (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)
    have h₂ := (hasDerivAt_const t (3:ℝ)).sub (((hasDerivAt_id t).pow 2).const_mul 7)
    have h := (((hasDerivAt_id t).mul h₁).mul h₂).div_const 8
    change HasDerivAt A _ t at h
    apply h.congr_deriv
    dsimp
    ring
  have hB' (t : ℝ) : HasDerivAt B (B' t) t := by
    have h := (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)
    have h' := ((((hasDerivAt_id t).pow 3).neg).mul (h.pow 2)).div_const 4
    change HasDerivAt B _ t at h'
    apply h'.congr_deriv
    dsimp [B']
    ring
  have hc : Continuous (legendre 4) := continuous_iff_continuousAt.mpr
    fun t => (legendre_derivative 4 t).continuousAt
  rw [half_resolvent_four hx]
  congr 1
  calc
    _ = (∫ t in (0:ℝ)..1, -A t*(2*(1:ℝ)*t)/(x^2-t^2)^2) := by
      simpa only [pow_one, Nat.cast_one, Nat.reduceAdd] using
        resolvent_ibp hx 1 A (legendre 4) hA' hc (by norm_num [A]) (by norm_num [A])
    _ = (∫ t in (0:ℝ)..1, B' t/(x^2-t^2)^2) := by
      congr 1; funext t; dsimp [A, B']; ring
    _ = (∫ t in (0:ℝ)..1, -B t*(2*(2:ℝ)*t)/(x^2-t^2)^3) := by
      simpa only [Nat.cast_ofNat] using
        resolvent_ibp hx 2 B B' hB' (by fun_prop) (by norm_num [B]) (by norm_num [B])
    _ = _ := by congr 1; funext t; dsimp [B]; ring

private theorem positive_legendre_integrand_integrable {x : ℝ} (hx : 1 < x) (k j : ℕ) :
    IntervalIntegrable (fun t : ℝ => (1-t^2)^j*t^4/(x^2-t^2)^k) volume 0 1 :=
  ((by fun_prop : ContinuousOn (fun t : ℝ => (1-t^2)^j*t^4) (Icc 0 1)).div
    (by fun_prop) (fun _ ht => pow_ne_zero _ (denom_pos hx ht).ne')).intervalIntegrable_of_Icc zero_le_one

theorem realLegendreQ_four_pos {x : ℝ} (hx : 1 < x) : 0 < realLegendreQ 4 x := by
  rw [realLegendreQ_four_integral hx]
  apply mul_pos (zero_lt_one.trans hx)
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (positive_legendre_integrand_integrable hx 3 2)
    (fun t ht => ?_) zero_lt_one
  have ht' : t^2 < 1 := by nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]
  exact div_pos (mul_pos (pow_pos (sub_pos.mpr ht') _) (pow_pos ht.1 _))
    (pow_pos (denom_pos hx (Ioo_subset_Icc_self ht)) _)

theorem realLegendreQ_four_le_three_div {x : ℝ} (hx : 1 < x) :
    realLegendreQ 4 x ≤ realLegendreQ 3 x / x := by
  rw [realLegendreQ_four_integral hx, realLegendreQ_three_integral hx, div_eq_mul_inv,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
  have hI : IntervalIntegrable (fun t : ℝ => (1-t^2)*t^4/(x^2-t^2)^2) volume 0 1 := by
    simpa only [pow_one] using positive_legendre_integrand_integrable hx 2 1
  apply intervalIntegral.integral_mono_on zero_le_one
    ((positive_legendre_integrand_integrable hx 3 2).const_mul x)
    (hI.mul_const x⁻¹)
  intro t ht
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have ht₂ : t^2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ ht.1 (by norm_num : (0:ℝ) ≤ 1)).mpr ht.2
  have hp := denom_pos hx ht
  have H : x*(1-t^2)/(x^2-t^2) ≤ x⁻¹ := by
    rw [← one_div]
    apply (div_le_div_iff₀ hp hx₀).mpr
    nlinarith [mul_nonneg (show 0 ≤ t^2 by positivity) (show 0 ≤ x^2-1 by nlinarith)]
  calc
    _ = ((1-t^2)*t^4/(x^2-t^2)^2) * (x*(1-t^2)/(x^2-t^2)) := by
      field_simp [hp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left H
      (div_nonneg (mul_nonneg (sub_nonneg.mpr ht₂) (pow_nonneg ht.1 _)) (pow_nonneg hp.le _))

/-- The numerical bound used in §B.5, directly from the Neumann integral. -/
theorem realLegendreQ_three_bound {x : ℝ} (hx : 1 < x) :
    realLegendreQ 3 x ≤ 2/(35*(x^2-1)^2) := by
  rw [realLegendreQ_three_integral hx]
  have h₁ : (0:ℝ) < x^2-1 := by nlinarith
  have hI : IntervalIntegrable (fun t : ℝ => (1-t^2)*t^4/(x^2-1)^2) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => (1-t^2)*t^4/(x^2-1)^2)).intervalIntegrable 0 1
  have hI' : IntervalIntegrable (fun t : ℝ => (1-t^2)*t^4/(x^2-t^2)^2) volume 0 1 := by
    simpa only [pow_one] using positive_legendre_integrand_integrable hx 2 1
  calc
    _ ≤ (∫ t in (0:ℝ)..1, (1-t^2)*t^4/(x^2-1)^2) := by
      apply intervalIntegral.integral_mono_on zero_le_one hI' hI
      intro t ht
      have ht₂ : t^2 ≤ 1 := by
        simpa only [one_pow] using (sq_le_sq₀ ht.1 (by norm_num : (0:ℝ) ≤ 1)).mpr ht.2
      exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht₂) (pow_nonneg ht.1 _))
        (pow_pos h₁ _) (pow_le_pow_left₀ h₁.le (by linarith) 2)
    _ = _ := by
      have he : (fun t : ℝ => (1-t^2)*t^4/(x^2-1)^2) =
          fun t => (t^4-t^6)/(x^2-1)^2 := by funext t; ring
      rw [he, intervalIntegral.integral_div, intervalIntegral.integral_sub
        (continuous_pow 4 |>.intervalIntegrable 0 1) (continuous_pow 6 |>.intervalIntegrable 0 1)]
      norm_num [integral_pow]
      field_simp [h₁.ne']

theorem axisLegendreD_three_bounds {u : ℝ} (hu : 0 < u) :
    0 ≤ axisLegendreD 3 u ∧ axisLegendreD 3 u < axisLegendreW 3 u ∧
      axisLegendreW 3 u ≤ 4/(1225*Real.sinh u^7) := by
  have hc : 1 < cosh u := one_lt_cosh.mpr hu.ne'
  have hs := sinh_pos_iff.mpr hu
  have hQ₄ := realLegendreQ_four_pos hc
  have hQ := realLegendreQ_four_le_three_div hc
  have hQ₃ : 0 < realLegendreQ 3 (cosh u) :=
    (div_pos_iff.mp (hQ₄.trans_le hQ)).resolve_right (fun h => (zero_lt_one.trans hc).not_gt h.2) |>.1
  have hle : realLegendreQ 4 (cosh u) ≤ realLegendreQ 3 (cosh u) :=
    hQ.trans (div_le_self hQ₃.le hc.le)
  have hbound := realLegendreQ_three_bound hc
  have he : cosh u^2-1 = sinh u^2 := by linarith [cosh_sq_sub_sinh_sq u]
  rw [he, ← pow_mul] at hbound
  unfold axisLegendreD
  rw [axisLegendreW_formula 3 hu, axisLegendreW_formula 4 hu]
  refine ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ₄.le hle 2) hs.le), ?_, ?_⟩
  · exact sub_lt_self _ (mul_pos hs (pow_pos hQ₄ _))
  · calc
      _ ≤ sinh u * (2/(35*sinh u^4))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ₃.le hbound 2) hs.le
      _ = _ := by field_simp [hs.ne']; norm_num

end

end PersymmetricExtremals.Chains.SineContinuum
