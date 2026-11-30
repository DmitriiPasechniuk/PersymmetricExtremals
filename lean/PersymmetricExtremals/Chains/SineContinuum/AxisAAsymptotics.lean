import PersymmetricExtremals.Chains.SineContinuum.AxisROrders
import PersymmetricExtremals.Chains.SineContinuum.CanonicalFormKernel
import PersymmetricExtremals.Chains.SineContinuum.HypergeometricEndpoint

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology

noncomputable section

private theorem axisLambda_one_sub (u : ℝ) : 1 - axisLambda u = (cosh (u/2)^2)⁻¹ := by
  unfold axisLambda
  rw [tanh_eq_sinh_div_cosh]
  have hc := (cosh_pos (u/2)).ne'
  field_simp
  nlinarith only [cosh_sq_sub_sinh_sq (u/2)]

private theorem axisA_square_forms (u : ℝ) :
    axisAOne u = 2*sqrt (axisLambda u)*hypergeometricF (axisLambda u)^2 ∧
    axisATwo u = 2*sqrt (axisLambda u)*hypergeometricF (1-axisLambda u)^2 := by
  have hl : 0 ≤ axisLambda u := sq_nonneg _
  have h4 : (axisLambda u ^ (1/4:ℝ))^2 = sqrt (axisLambda u) := by
    rw [← rpow_mul_natCast hl, sqrt_eq_rpow]; norm_num
  have h2 : sqrt (2:ℝ)^2 = 2 := sq_sqrt (by norm_num)
  constructor
  · unfold axisAOne; rw [axisPsiOne_formula, mul_pow, mul_pow, h4, h2]
  · unfold axisATwo; rw [axisPsiTwo_formula, mul_pow, mul_pow, h4, h2]

private theorem cosh_half_tendsto : Tendsto (fun u : ℝ => cosh (u/2)) atTop atTop := by
  refine tendsto_atTop_mono (fun u => ?_) ((tendsto_exp_atTop.comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))).atTop_div_const
      (by norm_num : (0:ℝ) < 2))
  rw [cosh_eq]
  simp only [Function.comp_apply, id]
  linarith only [exp_pos (-(u/2))]

private theorem axisLambda_complement_tendsto :
    Tendsto (fun u => 1 - axisLambda u) atTop (𝓝[>] 0) := by
  have h0 : Tendsto (fun u => 1 - axisLambda u) atTop (𝓝 0) := by
    simp_rw [axisLambda_one_sub]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
      cosh_half_tendsto)
  refine tendsto_nhdsWithin_iff.mpr ⟨h0, Eventually.of_forall fun u => ?_⟩
  rw [axisLambda_one_sub]
  exact inv_pos.mpr (pow_pos (cosh_pos _) 2)

private theorem sqrt_lambda_tendsto : Tendsto (fun u => sqrt (axisLambda u)) atTop (𝓝 1) := by
  have h : Tendsto (fun u => 1 - (1 - axisLambda u)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (axisLambda_complement_tendsto.mono_right nhdsWithin_le_nhds)
  simp only [sub_sub_cancel, sub_zero] at h
  have h2 := (continuous_sqrt.tendsto 1).comp h
  rw [sqrt_one] at h2
  exact h2

/-- `a_2 → 2` at infinity. -/
theorem axisATwo_tendsto : Tendsto axisATwo atTop (𝓝 2) := by
  have hF := canonicalForm_principal_endpoint_values.1.comp axisLambda_complement_tendsto
  have h := (sqrt_lambda_tendsto.const_mul 2).mul (hF.pow 2)
  simp only [mul_one, one_pow] at h
  refine h.congr fun u => ?_
  simp only [Function.comp_apply, (axisA_square_forms u).2]

private theorem log_sixteen_cosh (u : ℝ) :
    log (16/(1 - axisLambda u)) = u + log 4 + 2*log (1+exp (-u)) := by
  rw [axisLambda_one_sub, div_inv_eq_mul]
  have hc : cosh (u/2) = exp (u/2)*(1+exp (-u))/2 := by
    rw [cosh_eq, mul_add, mul_one, ← exp_add]
    ring_nf
  have hpos : 0 < 1+exp (-u) := by positivity
  rw [hc]
  have : 16*(exp (u/2)*(1+exp (-u))/2)^2 = 4*exp u*(1+exp (-u))^2 := by
    rw [div_pow, mul_pow, ← exp_nat_mul]; push_cast; ring_nf
  rw [this, log_mul (by positivity) (by positivity), log_mul (by norm_num) (exp_pos _).ne', log_exp,
    log_pow]
  push_cast; ring

/-- `a_1 = 2π^{-2}(u+log 4)^2(1+o(1))` at infinity. -/
theorem axisAOne_asymptotic :
    Tendsto (fun u => axisAOne u/(2/π^2*(u+log 4)^2)) atTop (𝓝 1) := by
  obtain ⟨δ, hδ, C, hC, hlog⟩ := hypergeometricF_endpoint_log
  set g := fun u : ℝ => (u+log 4)/π
  have hg : Tendsto g atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_id).atTop_div_const pi_pos
  -- the error term `F(λ) - g` is eventually bounded
  have hp := axisLambda_complement_tendsto
  have hE : ∀ᶠ u in atTop, |hypergeometricF (axisLambda u) - g u| ≤ C+2/π := by
    have hev : ∀ᶠ u in atTop, 1 - axisLambda u ∈ Ioo 0 (min δ 1) :=
      hp (Ioo_mem_nhdsGT (lt_min hδ one_pos))
    filter_upwards [hev, eventually_ge_atTop 0] with u hu hu0
    set p := 1 - axisLambda u
    have hb := hlog p ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
    rw [show 1 - p = axisLambda u by simp only [p]; ring] at hb
    have hl := abs_log_mul_self_lt p hu.1 (hu.2.le.trans (min_le_right _ _))
    rw [abs_mul, abs_of_pos hu.1] at hl
    have hCp : C*p*|log p| ≤ C := by
      calc C*p*|log p| = C*(|log p| * p) := by ring
        _ ≤ C*1 := mul_le_mul_of_nonneg_left hl.le hC
        _ = C := mul_one C
    have hL : log (16/p) = u + log 4 + 2*log (1+exp (-u)) := log_sixteen_cosh u
    have hl1 : 0 ≤ log (1+exp (-u)) := log_nonneg (by linarith only [exp_pos (-u)])
    have hl2 : log (1+exp (-u)) ≤ 1 := by
      have h := log_le_sub_one_of_pos (show 0 < 1+exp (-u) by positivity)
      have he : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hu0])
      linarith only [h, he]
    have hdiff : |(1/π)*log (16/p) - g u| ≤ 2/π := by
      rw [hL]
      simp only [g]
      rw [show 1/π*(u+log 4+2*log (1+exp (-u))) - (u+log 4)/π = 2*log (1+exp (-u))/π by ring]
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by linarith only [hl2]) pi_pos.le
    calc |hypergeometricF (axisLambda u) - g u|
        = |(hypergeometricF (axisLambda u) - 1/π*log (16/p)) + (1/π*log (16/p) - g u)| := by ring_nf
      _ ≤ |hypergeometricF (axisLambda u) - 1/π*log (16/p)| + |1/π*log (16/p) - g u| :=
          abs_add_le _ _
      _ ≤ C+2/π := by linarith only [hb, hCp, hdiff]
  have hratio : Tendsto (fun u => hypergeometricF (axisLambda u)/g u) atTop (𝓝 1) := by
    have hz : Tendsto (fun u => (hypergeometricF (axisLambda u) - g u)/g u) atTop (𝓝 0) := by
      have hM : Tendsto (fun u => (C+2/π)/g u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hg
      refine squeeze_zero_norm' ?_ hM
      filter_upwards [hE, hg.eventually_gt_atTop 0] with u hu hgu
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hgu]
      exact div_le_div_of_nonneg_right hu hgu.le
    have h1 := hz.const_add 1
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hg.eventually_gt_atTop 0] with u hgu
    field_simp
    ring
  have h := sqrt_lambda_tendsto.mul (hratio.pow 2)
  simp only [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hg.eventually_gt_atTop 0] with u hgu
  rw [(axisA_square_forms u).1]
  simp only [g] at hgu ⊢
  have hπ := pi_pos.ne'
  have hu4 : u + log 4 ≠ 0 := by
    intro h0; rw [h0, zero_div] at hgu; exact lt_irrefl 0 hgu
  field_simp

end
end PersymmetricExtremals.Chains.SineContinuum
