import PersymmetricExtremals.Chains.SineContinuum.ThetaIntegrals

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set Filter
open scoped Topology

private theorem thetaAxis_nome_tendsto_zero :
    Tendsto (fun v : ℝ => exp (-π*v)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos pi_pos))

theorem thetaAxis_sigma₁_tendsto_one :
    Tendsto (fun v : ℝ => sigma₁ (exp (-π*v))) atTop (𝓝 1) := by
  have hb : Tendsto (fun v : ℝ => (1-exp (-π*v))⁻¹) atTop (𝓝 1) := by
    simpa using (thetaAxis_nome_tendsto_zero.const_sub 1).inv₀ (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    exact sigma₁_lower (exp_pos _).le (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos pi_pos) hv))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    exact sigma₁_upper (exp_pos _).le (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos pi_pos) hv))

theorem thetaAxis_four_tendsto_one : Tendsto thetaFour atTop (𝓝 1) := by
  have hb : Tendsto (fun v : ℝ => 2 * exp (-π*v) / (1-exp (-π*v))) atTop (𝓝 0) := by
    have h := (thetaAxis_nome_tendsto_zero.const_mul 2).div
      (thetaAxis_nome_tendsto_zero.const_sub 1) (by norm_num)
    change Tendsto (fun v : ℝ => 2*exp (-π*v)/(1-exp (-π*v))) atTop (𝓝 (2*0/(1-0))) at h
    simpa only [mul_zero, sub_zero, zero_div] using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hb
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  rw [Real.norm_eq_abs, thetaFour_sigma₂ hv]
  exact sigma₂_deviation (exp_pos _).le
    (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos pi_pos) hv))

/-- The unweighted moment has the leading factor (16 v e^{-pi v}) at infinity.
The power of (v) is part of the leading term. -/
theorem thetaMoment_zero_normalized_limit :
    Tendsto (fun v : ℝ => thetaMomentAt 0 v / (v * exp (-π*v))) atTop (𝓝 16) := by
  have ht := ((thetaAxis_sigma₁_tendsto_one.pow 4).const_mul 16).mul
    (thetaThree_tendsto_one.pow 4) |>.mul (thetaAxis_four_tendsto_one.pow 4)
  have hlim : Tendsto
      (fun v : ℝ => 16 * sigma₁ (exp (-π*v))^4 * thetaThree v^4 * thetaFour v^4)
      atTop (𝓝 16) := by simpa using ht
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  unfold thetaMomentAt
  norm_num only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
  rw [thetaTwo_sigma₁ hv, mul_pow, mul_pow, ← exp_nat_mul,
    show ((4:ℕ):ℝ) * (-π*v/4) = -π*v by norm_num; ring]
  field_simp [hv.ne', (exp_pos (-π*v)).ne']
  ring

/-- Dividing by the exponential alone leaves a linearly growing factor. -/
theorem thetaMoment_zero_div_exp_tendsto_atTop :
    Tendsto (fun v : ℝ => thetaMomentAt 0 v / exp (-π*v)) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  have hh : ∀ᶠ v : ℝ in atTop, 8 < thetaMomentAt 0 v / (v*exp (-π*v)) :=
    thetaMoment_zero_normalized_limit.eventually (Ioi_mem_nhds (by norm_num : (8:ℝ)<16))
  filter_upwards [hh, eventually_ge_atTop (max 1 (M / 8))] with v hv hlarge
  have hvpos : 0 < v := zero_lt_one.trans_le ((le_max_left 1 (M/8)).trans hlarge)
  have hM : M ≤ 8*v := by
    have hM := (le_max_right 1 (M/8)).trans hlarge
    linarith
  apply hM.trans
  have he := mul_le_mul_of_nonneg_right hv.le hvpos.le
  have heq : thetaMomentAt 0 v / (v*exp (-π*v)) * v =
      thetaMomentAt 0 v / exp (-π*v) := by
    field_simp [hvpos.ne', (exp_pos _).ne']
  exact he.trans_eq heq

end

end PersymmetricExtremals.Chains.SineContinuum
