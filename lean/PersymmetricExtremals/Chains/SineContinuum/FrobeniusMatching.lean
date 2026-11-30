import PersymmetricExtremals.Chains.SineContinuum.FrobeniusSolutions
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology
noncomputable section

private theorem near_zero_interval {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, p ∈ Ioo 0 δ := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with p h₀ hδ'
  exact ⟨h₀, hδ'⟩

private theorem F_zero : hypergeometricF 0 = 1 := ordinaryHypergeometric_zero _ _ _

private theorem B_zero : scalarPowerSeries logarithmicCoefficient 0 = log 16 := by
  unfold scalarPowerSeries
  rw [tsum_eq_single 0]
  · simp [logarithmicCoefficient, regularCoefficient_zero, logarithmicCorrection_zero]
  · intro n hn
    simp [zero_pow hn]

private theorem F_limit :
    Tendsto hypergeometricF (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  rw [← F_zero]
  exact (F_derivative_series (p := 0) (by norm_num)).continuousAt.continuousWithinAt

private theorem B_limit :
    Tendsto (scalarPowerSeries logarithmicCoefficient) (𝓝[>] (0 : ℝ)) (𝓝 (log 16)) := by
  rw [← B_zero]
  exact (logarithmic_derivative_series (p := 0) (by norm_num)).continuousAt.continuousWithinAt

private theorem log_mul_self_limit :
    Tendsto (fun p : ℝ => log p * p) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one

private theorem regular_log_error_limit :
    Tendsto (fun p : ℝ => (hypergeometricF p - 1)*log p) (𝓝[>] 0) (𝓝 0) := by
  have hs := (F_derivative_series (p := 0) (by norm_num)).tendsto_slope_zero.mono_left
    (nhdsWithin_mono _ (fun _ hx => ne_of_gt hx))
  simp only [zero_add, F_zero, smul_eq_mul] at hs
  have h := hs.mul log_mul_self_limit
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [near_zero_interval zero_lt_one] with p hp
  field_simp [hp.1.ne']

private theorem logarithmicBranch_limit :
    Tendsto (fun p => logarithmicBranch p + log p) (𝓝[>] 0) (𝓝 (log 16)) := by
  have h := B_limit.sub regular_log_error_limit
  rw [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun p => by unfold logarithmicBranch; ring)

private theorem reflectedBranch_limit :
    Tendsto (fun p => reflectedSolution.value p + log p) (𝓝[>] 0) (𝓝 (log 16)) := by
  obtain ⟨δ, hδ, C, hC, h⟩ := hypergeometricF_endpoint_log
  have hlog : Tendsto (fun p : ℝ => π*C*p*|log p|) (𝓝[>] 0) (𝓝 0) := by
    have hh := log_mul_self_limit.abs.const_mul (π*C)
    rw [abs_zero, mul_zero] at hh
    apply hh.congr'
    filter_upwards [near_zero_interval zero_lt_one] with p hp
    rw [abs_mul, abs_of_pos hp.1]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlog
  filter_upwards [near_zero_interval hδ] with p hp
  have he : reflectedSolution.value p + log p - log 16 =
      π*(hypergeometricF (1-p) - (1/π)*log (16/p)) := by
    change π * hypergeometricF (1-p) + log p - log 16 = _
    rw [log_div (by norm_num : (16 : ℝ) ≠ 0) hp.1.ne']
    field_simp [pi_ne_zero]
    ring
  rw [he, norm_mul, Real.norm_of_nonneg pi_pos.le, Real.norm_eq_abs]
  have hb := mul_le_mul_of_nonneg_left (h p hp) pi_pos.le
  simpa only [mul_assoc] using hb

private theorem logarithmic_wronskian :
    ∀ p ∈ Ioo (0 : ℝ) 1, weightedWronskian regularSolution logarithmicSolution p = -1 := by
  let b := scalarPowerSeries logarithmicCoefficient
  let b' := scalarPowerSeries (derivativeCoefficients logarithmicCoefficient)
  let a' := regularSolution.firstDerivative
  let W (p : ℝ) :=
    p*(1-p)*(hypergeometricF p * b' p - b p * a' p) - (1-p)*(hypergeometricF p)^2
  have hW (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
      weightedWronskian regularSolution logarithmicSolution p = W p := by
    change p*(1-p)*(hypergeometricF p * logarithmicBranchFirst p -
      logarithmicBranch p * a' p) = _
    simp only [logarithmicBranchFirst, logarithmicBranch, W, b, b', a']
    field_simp [hp.1.ne']
    ring
  have hb1 : Tendsto b' (𝓝[>] (0 : ℝ)) (𝓝 (b' 0)) :=
    (logarithmic_second_derivative_series (p := 0) (by norm_num)).continuousAt.continuousWithinAt
  have ha1 : Tendsto a' (𝓝[>] (0 : ℝ)) (𝓝 (a' 0)) :=
    (F_second_derivative_series (p := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hx : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hxc : Tendsto (fun p : ℝ => 1-p) (𝓝[>] 0) (𝓝 1) := by
    have h₁ : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero] using h₁.sub hx
  have h0 : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    simpa [W] using ((hx.mul hxc).mul ((F_limit.mul hb1).sub (B_limit.mul ha1))).sub
      (hxc.mul (F_limit.pow 2))
  obtain ⟨c, hc⟩ := weightedWronskian_constant regularSolution logarithmicSolution
  have hh : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    exact (near_zero_interval zero_lt_one).mono (fun p hp => (hc p hp).symm.trans (hW p hp))
  rw [tendsto_nhds_unique hh h0] at hc
  exact hc

/-- Match the logarithmic solution fixed by the explicit endpoint constant. -/
theorem hypergeometricF_logarithmic_series {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    π * hypergeometricF (1-p) =
      scalarPowerSeries logarithmicCoefficient p - hypergeometricF p * log p := by
  obtain ⟨w, hw⟩ := weightedWronskian_constant regularSolution reflectedSolution
  let c := -w
  let A (y : ℝ) := (reflectedSolution.value y - c * logarithmicBranch y) / hypergeometricF y
  have hder (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : HasDerivAt A 0 y := by
    have hn := (hypergeometricF_pos (Ioo_subset_Ico_self hy)).ne'
    have hf := regularSolution.hasDerivAt_value y hy
    have hh := reflectedSolution.hasDerivAt_value y hy
    have hg := logarithmicSolution.hasDerivAt_value y hy
    have h := (hh.sub (hg.const_mul c)).div hf hn
    convert h using 1
    · rfl
    · have hR := hw y hy
      have hG := logarithmic_wronskian y hy
      change y*(1-y)*(hypergeometricF y * reflectedSolution.firstDerivative y -
        reflectedSolution.value y * regularSolution.firstDerivative y) = w at hR
      change y*(1-y)*(hypergeometricF y * logarithmicSolution.firstDerivative y -
        logarithmicBranch y * regularSolution.firstDerivative y) = -1 at hG
      have hn' : y*(1-y) ≠ 0 := mul_ne_zero hy.1.ne' (sub_pos.mpr hy.2).ne'
      symm
      apply (div_eq_iff (pow_ne_zero 2 hn)).mpr
      rw [zero_mul]
      simp only [Pi.sub_apply]
      change (reflectedSolution.firstDerivative y - c * logarithmicSolution.firstDerivative y) *
        hypergeometricF y - (reflectedSolution.value y - c * logarithmicBranch y) *
          regularSolution.firstDerivative y = 0
      apply (mul_right_cancel₀ hn')
      rw [zero_mul]
      dsimp only [c]
      linear_combination hR + w * hG
  obtain ⟨d, hd⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0 : ℝ) 1).isPreconnected
    (fun y hy => (hder y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hder y hy).deriv)
  have he (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      reflectedSolution.value y - logarithmicBranch y =
        (c-1)*logarithmicBranch y + d*hypergeometricF y := by
    have hh : reflectedSolution.value y - c*logarithmicBranch y = d*hypergeometricF y :=
      (div_eq_iff (hypergeometricF_pos (Ioo_subset_Ico_self hy)).ne').mp (hd y hy)
    linear_combination hh
  have hdiff : Tendsto (fun y => reflectedSolution.value y - logarithmicBranch y) (𝓝[>] 0) (𝓝 0) := by
    have h := reflectedBranch_limit.sub logarithmicBranch_limit
    rw [sub_self] at h
    exact h.congr' (Eventually.of_forall (fun _ => by ring))
  have hc : c = 1 := by
    by_contra hne
    have hh := (hdiff.sub (F_limit.const_mul d)).div_const (c-1)
    rw [mul_one, zero_sub] at hh
    have hlim : Tendsto logarithmicBranch (𝓝[>] 0) (𝓝 (-d/(c-1))) := by
      apply hh.congr'
      filter_upwards [near_zero_interval zero_lt_one] with y hy
      rw [he y hy, add_sub_cancel_right, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]
    have hlog := (logarithmicBranch_limit.sub hlim).congr'
      (Eventually.of_forall (fun y => by show logarithmicBranch y + log y - logarithmicBranch y = log y; ring))
    exact not_tendsto_nhds_of_tendsto_atBot tendsto_log_nhdsGT_zero _ hlog
  have hd₀ : d = 0 := by
    have hh : Tendsto (fun y => reflectedSolution.value y - logarithmicBranch y) (𝓝[>] 0) (𝓝 d) := by
      have h := F_limit.const_mul d
      rw [mul_one] at h
      apply h.congr'
      filter_upwards [near_zero_interval zero_lt_one] with y hy
      rw [he y hy, hc, sub_self, zero_mul, zero_add]
    exact tendsto_nhds_unique hh hdiff
  have h := he p hp
  rw [hc, hd₀, sub_self, zero_mul, zero_mul, add_zero, sub_eq_zero] at h
  exact h

end
end PersymmetricExtremals.Chains.SineContinuum
