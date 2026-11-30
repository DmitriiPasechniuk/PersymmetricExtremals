import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelAnalyticEndpoint
import PersymmetricExtremals.Chains.SineContinuum.LogarithmicSeries

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter FormalMultilinearSeries
open scoped Topology NNReal ENNReal

noncomputable section

private theorem boundedCoefficients_analyticAt_zero (a : ℕ → ℝ) (C : ℝ)
    (h : ∀ n, ‖a n‖ ≤ C) : AnalyticAt ℝ (scalarPowerSeries a) 0 := by
  let q : FormalMultilinearSeries ℝ ℝ ℝ := ofScalars ℝ a
  have hR : 1 ≤ q.radius := by
    rw [← ENNReal.coe_one]
    apply q.le_radius_of_bound C
    simpa only [q,ofScalars_norm,NNReal.coe_one,one_pow,mul_one] using h
  have he : q.sum = scalarPowerSeries a := by
    rw [show q.sum = ofScalarsSum a from rfl, ofScalarsSum_eq_tsum]
    simp only [smul_eq_mul]
    rfl
  exact he ▸ (q.hasFPowerSeriesOnBall (zero_lt_one.trans_le hR)).analyticAt

private theorem spatialAbelParameter_analyticAt_zero : AnalyticAt ℝ profileAbelParameter 0 := by
  unfold profileAbelParameter
  have hS : AnalyticAt ℝ (fun v : ℝ => sqrt (1-v)) 0 := by
    have hA : AnalyticAt ℝ sqrt ((fun v : ℝ => 1-v) 0) :=
      spatialAbel_sqrt_analyticAt (by norm_num)
    exact hA.comp (f := fun v : ℝ => 1-v) (analyticAt_const.sub analyticAt_id)
  exact (analyticAt_const.sub hS).div_const

private theorem spatialAbel_log_chart {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    log (profileAbelParameter v) = log v - log (2*(1+sqrt (1-v))) := by
  have hs := sq_sqrt (show 0 ≤ 1-v by linarith [hv.2])
  have hq : 0 < 2*(1+sqrt (1-v)) := by positivity
  have he : profileAbelParameter v = v/(2*(1+sqrt (1-v))) := by
    unfold profileAbelParameter
    apply (eq_div_iff hq.ne').2
    nlinarith
  rw [he,log_div hv.1.ne' hq.ne']

theorem spatialAbelPhi_logarithmic_chart :
    ∃ a b c : ℝ → ℝ, AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ b 0 ∧ AnalyticAt ℝ c 0 ∧
      profileAbelPhi =ᶠ[𝓝[>] (0:ℝ)] fun v =>
        sqrt v*(a v+b v*log v+c v*(log v)^2) := by
  let p := profileAbelParameter
  let J (v : ℝ) := 2*(1+sqrt (1-v))
  let U (v : ℝ) := hypergeometricF (p v) / π
  let V (v : ℝ) := scalarPowerSeries logarithmicCoefficient (p v)/π+U v*log (J v)
  have hp0 : p 0=0 := by simp [p,profileAbelParameter]
  have hF : AnalyticAt ℝ hypergeometricF (p 0) :=
    spatialAbel_hypergeometric_analyticAt (by rw [hp0]; norm_num)
  have hB : AnalyticAt ℝ (scalarPowerSeries logarithmicCoefficient) (p 0) := by
    rw [hp0]
    apply boundedCoefficients_analyticAt_zero _ logBound
    simpa only [pow_zero,mul_one] using log_bound
  have hU : AnalyticAt ℝ U 0 := (hF.comp (f:=p) spatialAbelParameter_analyticAt_zero).div_const
  have hJ : AnalyticAt ℝ J 0 := by
    have hS : AnalyticAt ℝ (fun v : ℝ => sqrt (1-v)) 0 := by
      have hA : AnalyticAt ℝ sqrt ((fun v : ℝ => 1-v) 0) :=
        spatialAbel_sqrt_analyticAt (by norm_num)
      exact hA.comp (f := fun v : ℝ => 1-v) (analyticAt_const.sub analyticAt_id)
    exact analyticAt_const.mul (analyticAt_const.add hS)
  have hJpos : 0 < J 0 := by dsimp [J]; positivity
  have hLog : AnalyticAt ℝ (fun v => log (J v)) 0 := (analyticAt_log hJpos).comp hJ
  have hV : AnalyticAt ℝ V 0 :=
    (hB.comp (f:=p) spatialAbelParameter_analyticAt_zero).div_const.add (hU.mul hLog)
  have hW : AnalyticAt ℝ (fun v => hypergeometricF (p v)^2) 0 :=
    (hF.comp (f:=p) spatialAbelParameter_analyticAt_zero).pow 2
  refine ⟨fun v => hypergeometricF (p v)^2*V v^2,
    fun v => -(hypergeometricF (p v)^2*(2*V v*U v)),
    fun v => hypergeometricF (p v)^2*U v^2,
    hW.mul (hV.pow 2), (hW.mul ((analyticAt_const.mul hV).mul hU)).neg,
    hW.mul (hU.pow 2),?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with v hv h1
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv,h1⟩
  have hP : p v ∈ Ioo (0:ℝ) 1 := by
    have h0 : 0 < sqrt (1-v) := sqrt_pos_of_pos (sub_pos.mpr h1)
    have hlt : sqrt (1-v) < 1 := (sqrt_lt' (by norm_num : (0:ℝ)<1)).2 (by linarith [hv'.1])
    unfold p profileAbelParameter
    constructor <;> linarith
  have hRefl : hypergeometricF (1-p v) = V v-U v*log v := by
    have h := hypergeometricF_logarithmic_series hP
    rw [show log (p v) = log v - log (J v) from spatialAbel_log_chart hv'] at h
    dsimp only [V,U]
    field_simp [pi_ne_zero]
    nlinarith only [h]
  change sqrt v * hypergeometricF (p v)^2 * hypergeometricF (1-p v)^2 = _
  rw [hRefl]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
