import PersymmetricExtremals.Chains.SineContinuum.ProfileAbelObjects
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter FormalMultilinearSeries
open scoped Topology NNReal ENNReal

noncomputable section

private theorem scalarSeries_norm {p : FormalMultilinearSeries ℝ ℝ ℝ} (n : ℕ) :
    ‖p n (fun _ => 1)‖ ≤ ‖p n‖ := by
  simpa only [norm_one,Finset.prod_const_one,mul_one] using (p n).le_opNorm (fun _ => 1)

private theorem scalarSeries_apply {p : FormalMultilinearSeries ℝ ℝ ℝ} (n : ℕ) (x : ℝ) :
    p n (fun _ => x) = p n (fun _ => 1) * x^n := by
  calc
    _ = p n (fun _ => x • (1:ℝ)) := by simp
    _ = _ := by rw [(p n).map_smul_univ]; simp [mul_comm]

private theorem analytic_even_sqrt {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (he : Function.Even g) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G 0 ∧
      (fun x => g (sqrt x)) =ᶠ[𝓝[Ici (0:ℝ)] 0] G := by
  obtain ⟨p,r,hp⟩ := hg
  obtain ⟨ρ,hρ,hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  let a (n : ℕ) := p n (fun _ => 1)
  let q : FormalMultilinearSeries ℝ ℝ ℝ := ofScalars ℝ (fun n => a (2*n))
  have hInj : Function.Injective (fun n : ℕ => 2*n) := by
    exact mul_right_injective₀ (two_ne_zero' ℕ)
  have hMajor := (p.summable_norm_mul_pow (hρr.trans_le hp.r_le)).comp_injective hInj
  have hq : (↑(ρ^2) : ℝ≥0∞) ≤ q.radius := by
    apply q.le_radius_of_summable
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hMajor
    intro n
    change ‖q n‖ * ((ρ^2 : ℝ≥0):ℝ)^n ≤ ‖p (2*n)‖ * (ρ:ℝ)^(2*n)
    simp only [q,ofScalars_norm,NNReal.coe_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right (scalarSeries_norm (2*n)) (by positivity)
  have hR : 0 < q.radius := by
    apply lt_of_lt_of_le _ hq
    exact_mod_cast pow_pos (show 0 < ρ by exact_mod_cast hρ) 2
  refine ⟨q.sum,(q.hasFPowerSeriesOnBall hR).analyticAt,?_⟩
  have hPos : 0 < (ρ:ℝ) := by exact_mod_cast hρ
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 (sq_pos_of_pos hPos))] with x hx hb
  let y := sqrt x
  have hy : 0 ≤ y := sqrt_nonneg _
  have hy2 : y^2 = x := sq_sqrt hx
  have hyρ : y < (ρ:ℝ) := by
    have hxb : x < (ρ:ℝ)^2 := by simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (show 0 ≤ x from hx)] using hb
    nlinarith
  have hDist (z : ℝ) (hz : ‖z‖ < (ρ:ℝ)) : z ∈ Metric.eball (0:ℝ) r := by
    apply Metric.eball_subset_eball hρr.le
    simpa [Metric.eball_coe,Metric.mem_ball,dist_zero_right] using hz
  have hY : y ∈ Metric.eball (0:ℝ) r := hDist y (by simpa [Real.norm_of_nonneg hy] using hyρ)
  have hNeg : -y ∈ Metric.eball (0:ℝ) r :=
    hDist (-y) (by simpa [norm_neg,Real.norm_of_nonneg hy] using hyρ)
  have hS (z : ℝ) (hz : z ∈ Metric.eball (0:ℝ) r) :
      HasSum (fun n => a n * z^n) (g z) := by
    have h := hp.hasSum hz
    rw [zero_add] at h
    have hTerm : (fun n => p n (fun _ => z)) = fun n => a n*z^n :=
      funext fun n => scalarSeries_apply n z
    rwa [hTerm] at h
  have hAverage := ((hS y hY).add (hS (-y) hNeg)).mul_right (1/2:ℝ)
  rw [he,show (g y+g y)*(1/2)=g y by ring] at hAverage
  have heven (n : ℕ) : (a (2*n)*y^(2*n)+a (2*n)*(-y)^(2*n))*(1/2) =
      a (2*n)*x^n := by
    rw [(even_two.mul_right n).neg_pow,pow_mul,hy2]
    ring
  have hodd (n : ℕ) :
      (a (2*n+1)*y^(2*n+1)+a (2*n+1)*(-y)^(2*n+1))*(1/2) = 0 := by
    rw [pow_succ (-y),(even_two.mul_right n).neg_pow,pow_succ y]
    ring
  let u (n : ℕ) := (a n*y^n+a n*(-y)^n)*(1/2:ℝ)
  have hEven : Summable (fun n => u (2*n)) := hAverage.summable.comp_injective hInj
  have hOdd : Summable (fun n => u (2*n+1)) := by convert summable_zero using 1; funext n; exact hodd n
  have hT := tsum_even_add_odd hEven hOdd
  change g y = q.sum x
  rw [show q.sum x = ∑' n, a (2*n)*x^n by
    rw [show q.sum x = ofScalarsSum (fun n => a (2*n)) x from rfl, ofScalars_sum_eq]
    simp only [smul_eq_mul]]
  change HasSum u (g y) at hAverage
  rw [← hAverage.tsum_eq, ← hT]
  simp only [u,heven,hodd,tsum_zero,add_zero]

theorem spatialAbel_hypergeometric_analyticAt {p : ℝ} (hp : ‖p‖<1) :
    AnalyticAt ℝ hypergeometricF p := by
  let q := ordinaryHypergeometricSeries ℝ (1/2:ℝ) (1/2) 1
  have hR : q.radius=1 := by
    apply ordinaryHypergeometricSeries_radius_eq_one
    intro n
    have hn : (0:ℝ) ≤ n := by positivity
    exact ⟨by linarith,by linarith,by linarith⟩
  apply (q.hasFPowerSeriesOnBall (hR ▸ zero_lt_one)).analyticAt_of_mem
  rw [hR,← ENNReal.coe_one,Metric.eball_coe,Metric.mem_ball,dist_zero_right,NNReal.coe_one]
  exact hp

theorem spatialAbel_sqrt_analyticAt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ sqrt x := by
  apply ((analyticAt_log hx).mul (analyticAt_const (v:=(1/2:ℝ)))).rexp'.congr
  filter_upwards [Ioi_mem_nhds hx] with y hy
  change exp (log y*(1/2)) = sqrt y
  rw [← rpow_def_of_pos (show 0 < y from hy), sqrt_eq_rpow]

theorem spatialAbelPhi_analyticWithinAt_one :
    AnalyticWithinAt ℝ profileAbelPhi (Icc (0:ℝ) 1) 1 := by
  let P (x : ℝ) := hypergeometricF ((1-x)/2)^2 * hypergeometricF ((1+x)/2)^2
  have hF := spatialAbel_hypergeometric_analyticAt (p:=1/2) (by norm_num)
  have hMinus : AnalyticAt ℝ (fun x : ℝ => (1-x)/2) 0 :=
    (analyticAt_const.sub analyticAt_id).div_const
  have hPlus : AnalyticAt ℝ (fun x : ℝ => (1+x)/2) 0 :=
    (analyticAt_const.add analyticAt_id).div_const
  have hP : AnalyticAt ℝ P 0 := by
    have hM : AnalyticAt ℝ hypergeometricF ((1-(0:ℝ))/2) := by simpa only [sub_zero] using hF
    have hU : AnalyticAt ℝ hypergeometricF ((1+(0:ℝ))/2) := by simpa only [add_zero] using hF
    exact ((hM.comp (f:=fun x : ℝ => (1-x)/2) hMinus).pow 2).mul
      ((hU.comp (f:=fun x : ℝ => (1+x)/2) hPlus).pow 2)
  have hE : Function.Even P := by
    intro x
    unfold P
    rw [sub_neg_eq_add,← sub_eq_add_neg,mul_comm]
  obtain ⟨G,hG,hEq⟩ := analytic_even_sqrt hP hE
  have hChart : AnalyticAt ℝ (fun v : ℝ => 1-v) 1 := analyticAt_const.sub analyticAt_id
  have hG' : AnalyticAt ℝ G (1-(1:ℝ)) := by simpa only [sub_self] using hG
  have hA := (spatialAbel_sqrt_analyticAt (x:=1) (by norm_num)).mul (hG'.comp hChart)
  apply hA.analyticWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hMap : Tendsto (fun v : ℝ => 1-v) (𝓝[Icc (0:ℝ) 1] 1) (𝓝[Ici (0:ℝ)] 0) := by
      have hCont : ContinuousWithinAt (fun v : ℝ => 1-v) (Icc (0:ℝ) 1) 1 := by fun_prop
      have h := hCont.tendsto_nhdsWithin (t:=Ici (0:ℝ)) fun v hv => sub_nonneg.mpr hv.2
      simpa only [sub_self] using h
    filter_upwards [hMap.eventually hEq] with v hv
    change profileAbelPhi v = sqrt v * G (1-v)
    rw [← hv]
    unfold profileAbelPhi profileAbelParameter P
    rw [show 1 - (1 - sqrt (1-v))/2 = (1 + sqrt (1-v))/2 by ring]
    ring
  · have h0 := hEq.eq_of_nhdsWithin (by simp : (0:ℝ) ∈ Ici 0)
    change profileAbelPhi 1 = sqrt 1 * G (1-1)
    rw [sub_self,← h0]
    norm_num [P,profileAbelPhi,profileAbelParameter]

end
end PersymmetricExtremals.Chains.SineContinuum
