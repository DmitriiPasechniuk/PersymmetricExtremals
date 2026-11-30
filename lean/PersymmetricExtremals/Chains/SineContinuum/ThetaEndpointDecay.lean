import PersymmetricExtremals.Chains.SineContinuum.ThetaAxisLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

private def thetaAxisFactor (i j k : ℕ) (v : ℝ) : ℝ :=
  (2 * sigma₁ (exp (-π*v)))^i * thetaThree v^j * thetaFour v^k

private theorem thetaAxisFactor_limit (i j k : ℕ) :
    Tendsto (thetaAxisFactor i j k) atTop (𝓝 ((2 : ℝ)^i)) := by
  have hs := (thetaAxis_sigma₁_tendsto_one.const_mul 2).pow i
  have h := (hs.mul (thetaThree_tendsto_one.pow j)).mul (thetaAxis_four_tendsto_one.pow k)
  change Tendsto (fun v : ℝ => (2 * sigma₁ (exp (-π*v)))^i * thetaThree v^j * thetaFour v^k) _ _
  simpa using h

private theorem thetaAxis_product {v : ℝ} (hv : 0 < v) (i j k : ℕ) :
    thetaTwo v^i * thetaThree v^j * thetaFour v^k =
      thetaAxisFactor i j k v * exp (-(i : ℝ) * π*v/4) := by
  rw [thetaTwo_sigma₁ hv, mul_pow, mul_pow, ← exp_nat_mul]
  rw [show (i : ℝ) * (-π*v/4) = -(i : ℝ) * π*v/4 by ring]
  unfold thetaAxisFactor
  ring

private theorem thetaEnergy_axis_factor {v : ℝ} (hv : 0 < v) :
    thetaEnergyAt v = thetaAxisFactor 6 0 6 v * (v^2 * exp (-((3/2)*π)*v)) := by
  have he := thetaAxis_product hv 6 0 6
  norm_num only [pow_zero, mul_one, Nat.cast_ofNat] at he
  rw [show -(6:ℝ)*π*v/4 = -((3/2)*π)*v by ring] at he
  rw [thetaEnergyAt, mul_assoc, he]
  ring

private theorem thetaMoment_axis_factor (a : ℕ) {v : ℝ} (hv : 0 < v) :
    thetaMomentAt a v = thetaAxisFactor (4+4*a) (4-4*a) 4 v *
      (v * exp (-(π*(1+(a : ℝ)))*v)) := by
  have he := thetaAxis_product hv (4+4*a) (4-4*a) 4
  have hexp : -((4+4*a : ℕ) : ℝ)*π*v/4 = -(π*(1+(a : ℝ)))*v := by push_cast; ring
  rw [hexp] at he
  unfold thetaMomentAt
  rw [show v * thetaTwo v^(4+4*a) * thetaThree v^(4-4*a) * thetaFour v^4 =
    v * (thetaTwo v^(4+4*a) * thetaThree v^(4-4*a) * thetaFour v^4) by ring, he]
  ring

/-- Large-period decay of the energy integrand in (8.1). -/
theorem thetaEnergy_normalized_limit :
    Tendsto (fun v : ℝ => thetaEnergyAt v / (v^2 * exp (-((3/2)*π)*v))) atTop (𝓝 64) := by
  have hlim : Tendsto (thetaAxisFactor 6 0 6) atTop (𝓝 64) := by
    simpa only [show (2:ℝ)^6 = 64 by norm_num] using thetaAxisFactor_limit 6 0 6
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  rw [thetaEnergy_axis_factor hv]
  field_simp [hv.ne', (exp_pos _).ne']

/-- Large-period decay of the moment integrands in (8.1). -/
theorem thetaMoment_normalized_limit (a : ℕ) :
    Tendsto
      (fun v : ℝ => thetaMomentAt a v / (v * exp (-(π*(1+(a : ℝ)))*v))) atTop
      (𝓝 ((2 : ℝ)^(4+4*a))) := by
  apply (thetaAxisFactor_limit (4+4*a) (4-4*a) 4).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  rw [thetaMoment_axis_factor a hv]
  field_simp [hv.ne', (exp_pos _).ne']

private theorem thetaTwo_axis_inverse {v : ℝ} (hv : 0 < v) :
    thetaTwo v = (sqrt v)⁻¹ * thetaFour v⁻¹ := by
  have h := thetaFour_inversion (inv_pos.mpr hv)
  rw [sqrt_inv, inv_inv, inv_inv] at h
  rw [h, inv_mul_cancel_left₀ (sqrt_pos.mpr hv).ne']

private theorem thetaAxis_product_inverse {v : ℝ} (hv : 0 < v)
    {i j k : ℕ} (h : i+j+k = 12) :
    thetaTwo v^i * thetaThree v^j * thetaFour v^k =
      (v⁻¹)^6 * ((thetaTwo v⁻¹)^k * (thetaThree v⁻¹)^j * (thetaFour v⁻¹)^i) := by
  let z := (sqrt v)⁻¹
  have hz : z^12 = (v⁻¹)^6 := by
    dsimp [z]
    rw [inv_pow, inv_pow, show (sqrt v)^12 = ((sqrt v)^2)^6 by ring, sq_sqrt hv.le]
  rw [thetaTwo_axis_inverse hv, thetaThree_inversion hv, thetaFour_inversion hv, mul_pow, mul_pow, mul_pow]
  change z^i * thetaFour v⁻¹ ^ i * (z^j * thetaThree v⁻¹ ^ j) *
    (z^k * thetaTwo v⁻¹ ^ k) = _
  calc
    _ = z^i * z^j * z^k *
        ((thetaTwo v⁻¹)^k * (thetaThree v⁻¹)^j * (thetaFour v⁻¹)^i) := by ring
    _ = _ := by rw [← pow_add, ← pow_add, h, hz]

private theorem thetaEnergy_inverse_factor {v : ℝ} (hv : 0 < v) :
    thetaEnergyAt v = thetaAxisFactor 6 0 6 v⁻¹ *
      ((v⁻¹)^4 * exp (-((3/2)*π)*v⁻¹)) := by
  have h := thetaAxis_product_inverse hv (i := 6) (j := 0) (k := 6) (by norm_num)
  have he := thetaAxis_product (inv_pos.mpr hv) 6 0 6
  norm_num only [pow_zero, mul_one, Nat.cast_ofNat] at h he
  rw [show -(6:ℝ)*π*v⁻¹/4 = -(3/2)*π*v⁻¹ by ring] at he
  rw [thetaEnergyAt, mul_assoc, h, he]
  field_simp [hv.ne']

private theorem thetaMoment_inverse_factor {a : ℕ} (ha : a ≤ 1) {v : ℝ} (hv : 0 < v) :
    thetaMomentAt a v = thetaAxisFactor 4 (4-4*a) (4+4*a) v⁻¹ *
      ((v⁻¹)^5 * exp (-π*v⁻¹)) := by
  have h := thetaAxis_product_inverse hv (i := 4+4*a) (j := 4-4*a) (k := 4) (by omega)
  have he := thetaAxis_product (inv_pos.mpr hv) 4 (4-4*a) (4+4*a)
  norm_num only [Nat.cast_ofNat] at he
  rw [show -(4:ℝ)*π*v⁻¹/4 = -π*v⁻¹ by ring] at he
  unfold thetaMomentAt
  rw [show v * thetaTwo v^(4+4*a) * thetaThree v^(4-4*a) * thetaFour v^4 =
    v * (thetaTwo v^(4+4*a) * thetaThree v^(4-4*a) * thetaFour v^4) by ring, h, he]
  field_simp [hv.ne']

private theorem tendsto_inverse_pow_exp_div (k : ℕ) (s : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun v : ℝ => ((v⁻¹)^k * exp (-c*v⁻¹)) / v^s)
      (𝓝[>] 0) (𝓝 0) := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k:ℝ)+s) c hc).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  have h : 0 < v := hv
  change (v⁻¹)^((k:ℝ)+s) * exp (-c*v⁻¹) = ((v⁻¹)^k * exp (-c*v⁻¹)) / v^s
  rw [rpow_add (inv_pos.mpr h), rpow_natCast, inv_rpow h.le, div_eq_mul_inv]
  ring

/-- The energy integrand approaches zero faster than every real power at the zero endpoint. -/
theorem thetaEnergy_small_flat (s : ℝ) :
    Tendsto (fun v : ℝ => thetaEnergyAt v / v^s) (𝓝[>] 0) (𝓝 0) := by
  have hl := ((thetaAxisFactor_limit 6 0 6).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).mul
    (tendsto_inverse_pow_exp_div 4 s (show 0 < (3/2)*π by positivity))
  rw [mul_zero] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  change thetaAxisFactor 6 0 6 v⁻¹ * (((v⁻¹)^4 * exp (-((3/2)*π)*v⁻¹)) / v^s) =
    thetaEnergyAt v / v^s
  rw [thetaEnergy_inverse_factor hv]
  ring

/-- Both moment integrands approach zero faster than every real power at zero. -/
theorem thetaMoment_small_flat {a : ℕ} (ha : a ≤ 1) (s : ℝ) :
    Tendsto (fun v : ℝ => thetaMomentAt a v / v^s) (𝓝[>] 0) (𝓝 0) := by
  have hl := ((thetaAxisFactor_limit 4 (4-4*a) (4+4*a)).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).mul (tendsto_inverse_pow_exp_div 5 s pi_pos)
  rw [mul_zero] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  change thetaAxisFactor 4 (4-4*a) (4+4*a) v⁻¹ * (((v⁻¹)^5 * exp (-π*v⁻¹)) / v^s) =
    thetaMomentAt a v / v^s
  rw [thetaMoment_inverse_factor ha hv]
  ring

/-- The complementary elliptic parameter has the leading term
(16 e^{-pi/v}) as the period ratio tends to zero. -/
theorem thetaComplement_small_normalized_limit :
    Tendsto (fun v : ℝ => (1-thetaTwo v^4 / thetaThree v^4) / exp (-π*v⁻¹))
      (𝓝[>] 0) (𝓝 16) := by
  have h := (thetaAxisFactor_limit 4 0 0).div (thetaThree_tendsto_one.pow 4) (by norm_num)
  norm_num at h
  have hl := h.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv' : 0 < v := hv
  change thetaAxisFactor 4 0 0 v⁻¹ / thetaThree v⁻¹ ^ 4 =
    (1-thetaTwo v^4 / thetaThree v^4) / exp (-π*v⁻¹)
  obtain ⟨_, _, hcomp, _, _⟩ := hypergeometric_theta_inversion hv'
  rw [hcomp, thetaFour_inversion hv', thetaThree_inversion hv', mul_pow, mul_pow]
  have h1 := thetaAxis_product (inv_pos.mpr hv') 4 0 0
  norm_num only [pow_zero, mul_one, Nat.cast_ofNat] at h1
  rw [show -(4:ℝ)*π*v⁻¹/4 = -π*v⁻¹ by ring] at h1
  rw [h1]
  field_simp [(sqrt_pos.mpr hv').ne', (exp_pos _).ne',
    (gaussianTheta_positive 0 (inv_pos.mpr hv')).ne']

theorem thetaComplement_small_bound :
    ∀ᶠ v : ℝ in 𝓝[>] 0,
      1-thetaTwo v^4 / thetaThree v^4 ≤ 17*exp (-π*v⁻¹) := by
  have hl : ∀ᶠ v : ℝ in 𝓝[>] 0,
      (1-thetaTwo v^4 / thetaThree v^4) / exp (-π*v⁻¹) < 17 :=
    thetaComplement_small_normalized_limit.eventually (Iio_mem_nhds (by norm_num : (16:ℝ)<17))
  exact hl.mono (fun _ h => ((div_lt_iff₀ (exp_pos _)).mp h).le)

private theorem gaussianTheta_measurable (a : ℝ) : Measurable (gaussianTheta a) := by
  unfold gaussianTheta
  apply Measurable.tsum
  intro j
  unfold gaussianThetaTerm
  fun_prop

private theorem thetaFour_measurable : Measurable thetaFour := by
  unfold thetaFour
  apply Measurable.tsum
  intro j
  unfold thetaFourTerm gaussianThetaTerm
  fun_prop

private theorem thetaAxisFactor_bounds (i j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ≥ 1, 0 ≤ thetaAxisFactor i j k v ∧ thetaAxisFactor i j k v ≤ C := by
  let q₀ := exp (-π)
  let B := (1-q₀)⁻¹
  have hq₀ : q₀ < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos pi_pos)
  have hB : 0 ≤ B := inv_nonneg.mpr (sub_nonneg.mpr hq₀.le)
  refine ⟨(2*B)^i * (1+2*B)^j * (1+2*B)^k, by positivity, fun v hv => ?_⟩
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  let q := exp (-π*v)
  have hq : 0 < q := exp_pos _
  have hq_le : q ≤ q₀ := exp_le_exp.mpr (by nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hv)])
  have hq_lt : q < 1 := hq_le.trans_lt hq₀
  have hinv : (1-q)⁻¹ ≤ B :=
    (inv_le_inv₀ (sub_pos.mpr hq_lt) (sub_pos.mpr hq₀)).mpr (sub_le_sub_left hq_le 1)
  have hs0 : 0 ≤ sigma₁ q := le_trans zero_le_one (sigma₁_lower hq.le hq_lt)
  have hs : sigma₁ q ≤ B := (sigma₁_upper hq.le hq_lt).trans hinv
  have ht₃0 : 0 ≤ thetaThree v := (gaussianTheta_positive 0 hv0).le
  have ht₃ : thetaThree v ≤ 1+2*B := by
    have h := (thetaThree_bounds hv0).2
    change thetaThree v - 1 ≤ 2*q/(1-q) at h
    rw [div_eq_mul_inv, mul_assoc] at h
    have hqinv : q * (1-q)⁻¹ ≤ B := by
      exact (mul_le_mul_of_nonneg_right hq_lt.le (inv_nonneg.mpr (sub_pos.mpr hq_lt).le)).trans
        (by simpa only [one_mul] using hinv)
    linarith
  have ht₄0 : 0 ≤ thetaFour v := (thetaFour_positive hv0).le
  have ht₄ : thetaFour v ≤ 1+2*B := by
    apply le_trans _ ht₃
    apply (pow_le_pow_iff_left₀ ht₄0 ht₃0 (by decide : (4 : ℕ) ≠ 0)).mp
    rw [theta_quartic hv0]
    exact le_add_of_nonneg_right (by positivity)
  unfold thetaAxisFactor
  change 0 ≤ (2 * sigma₁ q)^i * thetaThree v^j * thetaFour v^k ∧ _
  refine ⟨by positivity, ?_⟩
  gcongr

private theorem inverse_pow_exp_bound (k : ℕ) {d v : ℝ} (hd : 0 < d) (hv : 0 < v) :
    (v⁻¹)^k * exp (-d*v⁻¹) ≤ (k.factorial : ℝ) / d^k := by
  have h := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
    (Real.pow_div_factorial_le_exp (d*v⁻¹) (mul_nonneg hd.le (inv_nonneg.mpr hv.le)) k)
  rw [mul_pow] at h
  rw [neg_mul, exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (exp_pos _) (pow_pos hd k)).mpr
  rwa [mul_comm (v⁻¹ ^ k), mul_comm (k.factorial : ℝ)]

private theorem integrableOn_period_axis
    {f g₁ g₂ : ℝ → ℝ} (hf : Measurable f) {m k : ℕ} {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) {C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hg₁ : ∀ v ≥ 1, 0 ≤ g₁ v ∧ g₁ v ≤ C₁) (hg₂ : ∀ v ≥ 1, 0 ≤ g₂ v ∧ g₂ v ≤ C₂)
    (h₁ : ∀ v > 0, f v = g₁ v * (v^m * exp (-c*v)))
    (h₂ : ∀ v > 0, f v = g₂ v⁻¹ * ((v⁻¹)^k * exp (-d*v⁻¹))) :
    IntegrableOn f (Ioi 0) := by
  have hbase : IntegrableOn (fun v : ℝ => v^m * exp (-c*v)) (Ioi 0) := by
    simpa only [rpow_natCast, rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (m : ℝ))
        (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m)) zero_lt_one hc)
  have hlarge : IntegrableOn f (Ioi 1) := by
    apply ((hbase.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))).const_mul C₁).mono'
      hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv1 : 1 < v := hv
    have hv0 : 0 < v := zero_lt_one.trans hv1
    obtain ⟨hg0, hg⟩ := hg₁ v hv1.le
    rw [h₁ v hv0, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hg (by positivity)
  have hsmall : IntegrableOn f (Ioc 0 1) := by
    apply (integrableOn_const (C := C₂*((k.factorial : ℝ)/d^k))
      (ne_of_lt measure_Ioc_lt_top) (μ := volume) (s := Ioc (0:ℝ) 1)).mono'
      hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv0 := hv.1
    have hvinv : 1 ≤ v⁻¹ := (one_le_inv₀ hv0).mpr hv.2
    obtain ⟨hg0, hg⟩ := hg₂ v⁻¹ hvinv
    rw [h₂ v hv0, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul hg (inverse_pow_exp_bound k hd hv0) (by positivity) hC₂
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  exact hsmall.union hlarge

theorem thetaEnergy_integrable : IntegrableOn thetaEnergyAt (Ioi 0) := by
  obtain ⟨C, hC, hbound⟩ := thetaAxisFactor_bounds 6 0 6
  have hm : Measurable thetaEnergyAt := by
    unfold thetaEnergyAt
    exact ((measurable_id.pow_const (2 : ℕ)).mul ((gaussianTheta_measurable (1/2)).pow_const (6 : ℕ))).mul
      (thetaFour_measurable.pow_const (6 : ℕ))
  exact integrableOn_period_axis (m := 2) (k := 4) (c := (3/2)*π) (d := (3/2)*π)
    hm (by positivity) (by positivity) hC hbound hbound
    (fun _ hv => thetaEnergy_axis_factor hv) (fun _ hv => thetaEnergy_inverse_factor hv)

theorem thetaMoment_integrable {a : ℕ} (ha : a ≤ 1) :
    IntegrableOn (thetaMomentAt a) (Ioi 0) := by
  obtain ⟨C₁, _, hbound₁⟩ := thetaAxisFactor_bounds (4+4*a) (4-4*a) 4
  obtain ⟨C₂, hC₂, hbound₂⟩ := thetaAxisFactor_bounds 4 (4-4*a) (4+4*a)
  have hm : Measurable (thetaMomentAt a) := by
    unfold thetaMomentAt
    exact ((measurable_id.mul ((gaussianTheta_measurable (1/2)).pow_const (4+4*a))).mul
      ((gaussianTheta_measurable 0).pow_const (4-4*a))).mul (thetaFour_measurable.pow_const (4 : ℕ))
  exact integrableOn_period_axis (m := 1) (k := 5) (c := π*(1+(a:ℝ)))
    hm (by positivity) pi_pos hC₂ hbound₁ hbound₂
    (fun _ hv => by simpa only [pow_one] using thetaMoment_axis_factor a hv)
    (fun _ hv => thetaMoment_inverse_factor ha hv)

end

end PersymmetricExtremals.Chains.SineContinuum
