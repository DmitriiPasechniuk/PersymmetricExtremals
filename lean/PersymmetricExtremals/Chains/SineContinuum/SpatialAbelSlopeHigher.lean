import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelLogarithmicEndpoint
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology
noncomputable section

private theorem spatialAbel_deriv_eq_nhdsGT {f g : ℝ → ℝ}
    (h : f =ᶠ[𝓝[>] (0:ℝ)] g) :
    deriv f =ᶠ[𝓝[>] (0:ℝ)] deriv g := by
  filter_upwards [h.derivWithin,self_mem_nhdsWithin] with v he hv
  rw [derivWithin_of_isOpen isOpen_Ioi hv,derivWithin_of_isOpen isOpen_Ioi hv] at he
  exact he

private def logProfile (α : ℝ) (a b c : ℝ → ℝ) (v : ℝ) : ℝ :=
  v^α * (a v+b v*log v+c v*(log v)^2)

private theorem logProfile_deriv (α : ℝ) {a b c : ℝ → ℝ} {v : ℝ} (hv : 0 < v)
    (ha : DifferentiableAt ℝ a v) (hb : DifferentiableAt ℝ b v)
    (hc : DifferentiableAt ℝ c v) :
    deriv (logProfile α a b c) v =
      logProfile (α-1)
        (fun x => α*a x+x*deriv a x+b x)
        (fun x => α*b x+x*deriv b x+2*c x)
        (fun x => α*c x+x*deriv c x) v := by
  have hL := hasDerivAt_log hv.ne'
  have hR := hasDerivAt_rpow_const (x:=v) (p:=α) (Or.inl hv.ne')
  have h := hR.mul ((ha.hasDerivAt.add (hb.hasDerivAt.mul hL)).add
    (hc.hasDerivAt.mul (hL.pow 2)))
  change HasDerivAt (logProfile α a b c) _ v at h
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply] at h
  rw [h.deriv]
  have hpow : v^α = v^(α-1)*v := by
    calc
      _ = v^((α-1)+1) := by rw [sub_add_cancel]
      _ = _ := by rw [rpow_add hv,rpow_one]
  unfold logProfile
  rw [hpow]
  field_simp [hv.ne']
  ring

theorem spatialAbelPhi_iteratedDeriv_logarithmic (n : ℕ) :
    ∃ a b c : ℝ → ℝ, AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ b 0 ∧ AnalyticAt ℝ c 0 ∧
      iteratedDeriv n profileAbelPhi =ᶠ[𝓝[>] (0:ℝ)] logProfile (1/2-(n:ℝ)) a b c := by
  induction n with
  | zero =>
    obtain ⟨a,b,c,ha,hb,hc,he⟩ := spatialAbelPhi_logarithmic_chart
    refine ⟨a,b,c,ha,hb,hc,?_⟩
    rw [iteratedDeriv_zero,Nat.cast_zero,sub_zero]
    exact he.trans (Eventually.of_forall fun v => by dsimp only [logProfile]; rw [sqrt_eq_rpow])
  | succ n ih =>
    obtain ⟨a,b,c,ha,hb,hc,he⟩ := ih
    let α : ℝ := 1/2-(n:ℝ)
    have hA : AnalyticAt ℝ (fun x => α*a x+x*deriv a x+b x) 0 :=
      ((analyticAt_const.mul ha).add (analyticAt_id.mul ha.deriv)).add hb
    have hB : AnalyticAt ℝ (fun x => α*b x+x*deriv b x+2*c x) 0 :=
      ((analyticAt_const.mul hb).add (analyticAt_id.mul hb.deriv)).add (analyticAt_const.mul hc)
    have hC : AnalyticAt ℝ (fun x => α*c x+x*deriv c x) 0 :=
      (analyticAt_const.mul hc).add (analyticAt_id.mul hc.deriv)
    refine ⟨_,_,_,hA,hB,hC,?_⟩
    rw [iteratedDeriv_succ]
    have h1 := spatialAbel_deriv_eq_nhdsGT he
    filter_upwards [h1,self_mem_nhdsWithin,
      ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hb.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hc.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with v hv hvpos ha' hb' hc'
    rw [hv,logProfile_deriv α hvpos ha'.differentiableAt hb'.differentiableAt hc'.differentiableAt]
    rw [Nat.cast_succ,← sub_sub]

private theorem logProfile_scaled_tendsto_zero {η : ℝ} (hη : 0<η)
    (α : ℝ) {a b c : ℝ → ℝ}
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) (hc : ContinuousAt c 0) :
    Tendsto (fun v => v^(η-α)*logProfile α a b c v) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hPow : Tendsto (fun v : ℝ => v^η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hCont : ContinuousAt (fun v : ℝ => v^η) 0 :=
      continuousAt_id.rpow_const (p:=η) (Or.inr hη.le)
    have h := hCont.tendsto
    change Tendsto (fun v : ℝ => v^η) (𝓝 0) (𝓝 ((0:ℝ)^η)) at h
    rw [zero_rpow hη.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hLog := tendsto_log_mul_rpow_nhdsGT_zero hη
  have hLogSq : Tendsto (fun v : ℝ => (log v)^2 * v^η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (tendsto_log_mul_rpow_nhdsGT_zero (show 0<η/2 by positivity)).pow 2
    rw [zero_pow (by norm_num : (2:ℕ)≠0)] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [mul_pow,pow_two (v^(η/2)),← rpow_add (show 0 < v from hv)]
    rw [show η/2+η/2=η by ring]
  have hA : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 (a 0)) := ha.tendsto.mono_left nhdsWithin_le_nhds
  have hB : Tendsto b (𝓝[>] (0:ℝ)) (𝓝 (b 0)) := hb.tendsto.mono_left nhdsWithin_le_nhds
  have hC : Tendsto c (𝓝[>] (0:ℝ)) (𝓝 (c 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have h := ((hA.mul hPow).add (hB.mul hLog)).add (hC.mul hLogSq)
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  unfold logProfile
  rw [← mul_assoc (v^(η-α)) (v^α),← rpow_add (show 0 < v from hv),sub_add_cancel]
  ring

theorem spatialAbelPhi_iteratedDeriv_scaled_tendsto_zero (n : ℕ) {δ : ℝ} (hδ : δ<1/2) :
    Tendsto (fun v => v^((n:ℝ)-δ)*iteratedDeriv n profileAbelPhi v)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := spatialAbelPhi_iteratedDeriv_logarithmic n
  have h := logProfile_scaled_tendsto_zero (show 0<1/2-δ by linarith) (1/2-(n:ℝ))
    ha.continuousAt hb.continuousAt hc.continuousAt
  rw [show 1/2-δ-(1/2-(n:ℝ))=(n:ℝ)-δ by ring] at h
  refine h.congr' ?_
  filter_upwards [he] with v hv
  rw [hv]

end
end PersymmetricExtremals.Chains.SineContinuum
