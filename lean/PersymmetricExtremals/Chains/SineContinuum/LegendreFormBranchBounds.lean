import PersymmetricExtremals.Chains.SineContinuum.LegendreFormFlux
import PersymmetricExtremals.Chains.SineContinuum.LegendreFormBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace PersymmetricExtremals.Chains.SineContinuum.LegendreForm

open Real Set Filter
open scoped Topology
noncomputable section

private theorem parameterThird_continuousAt {p : ℝ} (hp : ‖p‖ < 1) :
    ContinuousAt parameterThird p := by
  let a₀ := regularCoefficient
  let a₁ := derivativeCoefficients a₀
  let a₂ := derivativeCoefficients a₁
  let a₃ := derivativeCoefficients a₂
  have h₁ (n : ℕ) : ‖a₁ n‖ ≤ (1 : ℝ) * ((n:ℝ)+1)^1 := by
    simpa only [a₁, a₀, pow_zero, mul_one] using
      derivativeCoefficients_bound a₀ 1 0 zero_le_one regular_bound n
  have h₂ (n : ℕ) : ‖a₂ n‖ ≤ (2 : ℝ) * ((n:ℝ)+1)^2 := by
    simpa only [a₂, one_mul, pow_one] using
      derivativeCoefficients_bound a₁ 1 1 zero_le_one h₁ n
  have h₃ (n : ℕ) : ‖a₃ n‖ ≤ ((2 : ℝ)*2^2) * ((n:ℝ)+1)^3 :=
    derivativeCoefficients_bound a₂ 2 2 (by norm_num) h₂ n
  exact (scalarPowerSeries_hasDerivAt a₃ ((2 : ℝ)*2^2) 3 (by positivity) h₃ hp).continuousAt

theorem leftMode_derivatives_closed {s : ℝ} (hs : s ∈ Ico (0:ℝ) π) :
    iteratedDeriv 1 leftMode s = leftFirst s ∧ iteratedDeriv 2 leftMode s = leftSecond s ∧
      iteratedDeriv 3 leftMode s = leftThird s := by
  have hpow := angularParameter_mem hs
  have he : angularParameter s < (1 : ℝ) := hpow.2
  have hloc : ∀ᶠ x in 𝓝 s, ‖angularParameter x‖ < 1 := by
    have hc := (angularParameter_hasDerivAt s).continuousAt.norm
    exact hc.eventually_mem (Iio_mem_nhds (by simpa only [norm_of_nonneg hpow.1] using he))
  have hfirst : deriv leftMode =ᶠ[𝓝 s] leftFirst := by
    filter_upwards [hloc] with x hx
    exact ((parameter_hasDerivAt hx).comp x (angularParameter_hasDerivAt x)).deriv.trans
      (mul_comm _ _)
  have hsecond : deriv leftFirst =ᶠ[𝓝 s] leftSecond := by
    filter_upwards [hloc] with x hx
    have hp := (parameterFirst_hasDerivAt hx).comp x (angularParameter_hasDerivAt x)
    have hd := (((hasDerivAt_sin x).div_const 2).mul hp).deriv
    change deriv leftFirst x = _ at hd
    rw [hd]
    unfold leftSecond
    simp only [Function.comp_apply]
    ring
  have hsecond' : deriv (deriv leftMode) =ᶠ[𝓝 s] leftSecond :=
    hfirst.deriv.trans hsecond
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  exact ⟨hfirst.eq_of_nhds, hsecond'.eq_of_nhds,
    hsecond'.deriv.eq_of_nhds.trans (leftSecond_hasDerivAt hs).deriv⟩

theorem leftIterated_continuousOn {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    ContinuousOn (iteratedDeriv j leftMode) (Ico (0:ℝ) π) := by
  have he : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases he with rfl | rfl | rfl
  · refine (HasDerivAt.continuousOn fun x hx => leftFirst_hasDerivAt hx).congr ?_
    exact fun _ hx => (leftMode_derivatives_closed hx).1
  · refine (HasDerivAt.continuousOn fun x hx => leftSecond_hasDerivAt hx).congr ?_
    exact fun _ hx => (leftMode_derivatives_closed hx).2.1
  · have hc : ContinuousOn leftThird (Ico (0:ℝ) π) := by
      intro x hx
      have ha := (angularParameter_hasDerivAt x).continuousAt
      have hp := angularParameter_mem hx
      have hn : ‖angularParameter x‖ < 1 := by simpa [norm_of_nonneg hp.1] using hp.2
      have h₁ := (parameterFirst_hasDerivAt hn).continuousAt.comp ha
      have h₂ := (parameterSecond_hasDerivAt hn).continuousAt.comp ha
      have h₃ := (parameterThird_continuousAt hn).comp ha
      have hc := continuous_cos.continuousAt (x := x)
      have hs := continuous_sin.continuousAt (x := x)
      exact (((((hs.div_const 2).neg.mul h₁).add
        (((continuousAt_const.mul (hc.div_const 2)).mul (hs.div_const 2)).mul h₂)).add
        (((hs.div_const 2).pow 3).mul h₃))).continuousWithinAt
    exact hc.congr (fun _ hx => (leftMode_derivatives_closed hx).2.2)

theorem right_iteratedDeriv (j : ℕ) (s : ℝ) :
    iteratedDeriv j rightMode s = (-1 : ℝ)^j * iteratedDeriv j leftMode (π-s) := by
  change iteratedDeriv j (fun x => leftMode (π-x)) s = _
  simpa only [smul_eq_mul] using
    congrFun (iteratedDeriv_comp_const_sub (n := j) (f := leftMode) (s := π)) s

theorem rightIterated_continuousOn {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    ContinuousOn (iteratedDeriv j rightMode) (Ioc (0:ℝ) π) := by
  have hmap : MapsTo (fun x : ℝ => π-x) (Ioc 0 π) (Ico 0 π) :=
    fun _ hs => ⟨sub_nonneg.mpr hs.2, sub_lt_self _ hs.1⟩
  have h := (leftIterated_continuousOn hj hj').comp
    ((continuous_const.sub continuous_id).continuousOn (s := Ioc (0:ℝ) π)) hmap
  exact (continuousOn_const.mul h).congr fun x _ => right_iteratedDeriv j x

theorem iteratedDeriv_leftKernelBranch (j : ℕ) (s t : ℝ) :
    iteratedDeriv j (leftKernelBranch t) s = ((π/2)*rightMode t)*iteratedDeriv j leftMode s :=
  iteratedDeriv_const_mul_field _ _

theorem iteratedDeriv_rightKernelBranch (j : ℕ) (s t : ℝ) :
    iteratedDeriv j (rightKernelBranch t) s = ((π/2)*leftMode t)*iteratedDeriv j rightMode s :=
  iteratedDeriv_const_mul_field _ _

end
end PersymmetricExtremals.Chains.SineContinuum.LegendreForm
