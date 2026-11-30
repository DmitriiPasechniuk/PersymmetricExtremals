import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelLogarithmicEndpoint
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter Asymptotics
open scoped Topology
noncomputable section

private theorem spatialAbel_log_pow_majorant {m : ℕ} (hm : m≤2) :
    (fun v : ℝ => (log v)^m) =O[𝓝[>] (0:ℝ)] fun v => (log v)^2 := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1:ℝ))] with v hv
  rw [one_mul,norm_pow,norm_pow]
  apply pow_le_pow_right₀ _ hm
  rw [Real.norm_eq_abs,abs_of_nonpos (hv.trans (by norm_num))]
  linarith

private def spatialAbelLogRemainderTerm (a : ℝ → ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  sqrt v*((a v-a 0)*(log v)^m)

private theorem spatialAbel_analytic_quotient_bound {a : ℝ → ℝ} (ha : AnalyticAt ℝ a 0) :
    (fun v => (a v-a 0)/v) =O[𝓝[>] (0:ℝ)] fun _ => (1:ℝ) := by
  have h := ha.differentiableAt.isBigO_sub.mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨C,hC⟩ := isBigO_iff.1 h
  refine IsBigO.of_bound C ?_
  filter_upwards [hC,self_mem_nhdsWithin] with v hV hv
  have h0 : 0 < v := hv
  change ‖a v-a 0‖ ≤ C*‖v-0‖ at hV
  rw [sub_zero,Real.norm_of_nonneg h0.le] at hV
  rw [norm_div,Real.norm_of_nonneg h0.le,norm_one,mul_one]
  exact (div_le_iff₀ h0).2 hV

private theorem spatialAbel_logRemainderTerm_hasDerivAt {a : ℝ → ℝ} (m : ℕ)
    {v : ℝ} (hv : 0<v) (ha : DifferentiableAt ℝ a v) :
    HasDerivAt (spatialAbelLogRemainderTerm a m)
      (let q := (a v-a 0)/v
       sqrt v*((1/2)*(q*(log v)^m)+deriv a v*(log v)^m+
         (m:ℝ)*(q*(log v)^(m-1)))) v := by
  have h := (hasDerivAt_sqrt hv.ne').mul
    ((ha.hasDerivAt.sub_const (a 0)).mul ((hasDerivAt_log hv.ne').pow m))
  apply h.congr_deriv
  dsimp only
  have hEq : 1/(2*sqrt v)=sqrt v*(1/2)/v := by
    field_simp [hv.ne',(sqrt_pos_of_pos hv).ne']
    nlinarith only [sq_sqrt hv.le]
  simp only [Pi.mul_apply,Pi.pow_apply]
  rw [hEq]
  ring

private theorem spatialAbel_logRemainderTerm_bound {a : ℝ → ℝ} (ha : AnalyticAt ℝ a 0)
    {m : ℕ} (hm : m≤2) :
    (∀ᶠ v in 𝓝[>] (0:ℝ), DifferentiableAt ℝ (spatialAbelLogRemainderTerm a m) v) ∧
    spatialAbelLogRemainderTerm a m =O[𝓝[>] (0:ℝ)] (fun v => v^(3/2:ℝ)*(log v)^2) ∧
    deriv (spatialAbelLogRemainderTerm a m) =O[𝓝[>] (0:ℝ)] (fun v => sqrt v*(log v)^2) := by
  let q (v : ℝ) := (a v-a 0)/v
  have hQ : q =O[𝓝[>] (0:ℝ)] (fun _ => (1:ℝ)) :=
    spatialAbel_analytic_quotient_bound ha
  have hLog := spatialAbel_log_pow_majorant hm
  have hLog' := spatialAbel_log_pow_majorant (m:=m-1) (by omega)
  have hDa : deriv a =O[𝓝[>] (0:ℝ)] (fun _ => (1:ℝ)) :=
    ha.deriv.continuousAt.isBigO.mono nhdsWithin_le_nhds
  have hReg : ∀ᶠ v in 𝓝[>] (0:ℝ), HasDerivAt (spatialAbelLogRemainderTerm a m)
      (sqrt v*((1/2)*(q v*(log v)^m)+deriv a v*(log v)^m+
        (m:ℝ)*(q v*(log v)^(m-1)))) v := by
    filter_upwards [ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with v hAv hv
    exact spatialAbel_logRemainderTerm_hasDerivAt m hv hAv.differentiableAt
  refine ⟨hReg.mono (fun _ h => h.differentiableAt),?_,?_⟩
  · have h := (isBigO_refl (fun v : ℝ => v*sqrt v) (𝓝[>] (0:ℝ))).mul (hQ.mul hLog)
    refine h.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have h0 : 0<v := hv
      change (v*sqrt v)*(q v*(log v)^m)=spatialAbelLogRemainderTerm a m v
      unfold q spatialAbelLogRemainderTerm
      field_simp [h0.ne']
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have h0 : 0<v := hv
      change (v*sqrt v)*(1*(log v)^2)=v^(3/2:ℝ)*(log v)^2
      rw [one_mul,show (3/2:ℝ)=1+1/2 by norm_num,rpow_add h0,rpow_one,← sqrt_eq_rpow]
  · have hA := (hQ.mul hLog).const_mul_left (1/2:ℝ)
    have hB := hDa.mul hLog
    have hC := (hQ.mul hLog').const_mul_left (m:ℝ)
    have hCM := ((hA.add hB).add hC).congr_right
      (fun _ => one_mul _)
    have h := (isBigO_refl sqrt (𝓝[>] (0:ℝ))).mul hCM
    refine h.congr' ?_ EventuallyEq.rfl
    filter_upwards [hReg] with v hv
    exact hv.deriv.symm

theorem spatialAbelPhi_logarithmic_remainder :
    ∃ b₀ b₁ b₂ : ℝ, ∃ R : ℝ → ℝ,
      profileAbelPhi =ᶠ[𝓝[>] (0:ℝ)] (fun v =>
        sqrt v*(b₀+b₁*log v+b₂*(log v)^2)+R v) ∧
      R =O[𝓝[>] (0:ℝ)] (fun v => v^(3/2:ℝ)*(log v)^2) ∧
      (∀ᶠ v in 𝓝[>] (0:ℝ), DifferentiableAt ℝ R v) ∧
      deriv R =O[𝓝[>] (0:ℝ)] (fun v => sqrt v*(log v)^2) := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := spatialAbelPhi_logarithmic_chart
  let A := spatialAbelLogRemainderTerm a 0
  let B := spatialAbelLogRemainderTerm b 1
  let C := spatialAbelLogRemainderTerm c 2
  let R (v : ℝ) := A v+B v+C v
  have hA := spatialAbel_logRemainderTerm_bound ha (m:=0) (by norm_num)
  have hB := spatialAbel_logRemainderTerm_bound hb (m:=1) (by norm_num)
  have hC := spatialAbel_logRemainderTerm_bound hc (m:=2) (by norm_num)
  refine ⟨a 0,b 0,c 0,R,?_,(hA.2.1.add hB.2.1).add hC.2.1,?_,?_⟩
  · filter_upwards [he] with v hv
    rw [hv]
    simp only [R,A,B,C,spatialAbelLogRemainderTerm,pow_zero,pow_one,mul_one]
    ring
  · filter_upwards [hA.1,hB.1,hC.1] with v ha' hb' hc'
    exact (ha'.add hb').add hc'
  · refine ((hA.2.2.add hB.2.2).add hC.2.2).congr' ?_ EventuallyEq.rfl
    filter_upwards [hA.1,hB.1,hC.1] with v ha' hb' hc'
    exact (((ha'.hasDerivAt.add hb'.hasDerivAt).add hc'.hasDerivAt).deriv).symm

end
end PersymmetricExtremals.Chains.SineContinuum
