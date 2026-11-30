import PersymmetricExtremals.Chains.SineContinuum.SpatialGreenEnergyParts
import PersymmetricExtremals.Chains.SineContinuum.LegendreFormParameter
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem spatialWeight_reflect (p : ℝ) : spatialWeight (1-p) = spatialWeight p := by
  simp only [spatialWeight,sub_sub_cancel,mul_comm (1-p) p]

theorem spatialZOne_reflect (p : ℝ) : spatialZOne (1-p) = spatialZOne p := by
  simp only [spatialZOne,spatialWeight_reflect,sub_sub_cancel]
  ring

theorem spatialDirichletGreen_reflect (s p : ℝ) :
    spatialDirichletGreen (1-s) (1-p) = spatialDirichletGreen s p := by
  rcases le_total s p with h|h
  · have hh : 1-p≤1-s := sub_le_sub_left h _
    rw [spatialDirichletGreen,spatialDirichletGreen,min_eq_right hh,max_eq_left hh,
      min_eq_left h,max_eq_right h,sub_sub_cancel]
    ring
  · have hh : 1-s≤1-p := sub_le_sub_left h _
    rw [spatialDirichletGreen,spatialDirichletGreen,min_eq_left hh,max_eq_right hh,
      min_eq_right h,max_eq_left h,sub_sub_cancel]
    ring

theorem spatialZOne_nonneg {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) : 0≤spatialZOne p := by
  have hF := hypergeometricF_pos (Ioo_subset_Ico_self hp)
  have hR := hypergeometricF_pos (Ioo_subset_Ico_self (reflect_mem hp))
  unfold spatialZOne spatialWeight
  positivity

private theorem spatialZOne_left_envelope {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    spatialZOne p ≤ ((π/4)*hypergeometricF p)*
      (sqrt p-(1/π)*(sqrt p*log p)) := by
  have hF := hypergeometricF_pos (Ioo_subset_Ico_self hp)
  have hR := hypergeometricF_pos (Ioo_subset_Ico_self (reflect_mem hp))
  have hU := (LegendreForm.parameter_value_bounds (Ioo_subset_Ico_self (reflect_mem hp))).2
  rw [sub_sub_cancel] at hU
  have hw : spatialWeight p ≤ sqrt p :=
    sqrt_le_sqrt (mul_le_of_le_one_right hp.1.le (sub_le_self 1 hp.1.le))
  have hp0 : 0≤(π/4)*hypergeometricF p := by positivity
  calc
    _ = ((π/4)*hypergeometricF p)*(spatialWeight p*hypergeometricF (1-p)) := by
      unfold spatialZOne
      ring
    _ ≤ ((π/4)*hypergeometricF p)*(sqrt p*hypergeometricF (1-p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hR.le) hp0
    _ ≤ ((π/4)*hypergeometricF p)*(sqrt p*(1-(1/π)*log p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU (sqrt_nonneg _)) hp0
    _ = _ := by ring

theorem spatialZOne_left_limit : Tendsto spatialZOne (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h₀ : Tendsto (fun p : ℝ => p) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [sqrt_zero,Function.comp_def] using continuous_sqrt.continuousAt.tendsto.comp h₀
  have hF := ((F_derivative_series (p := 0) (by norm_num)).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hlog : Tendsto (fun p : ℝ => sqrt p*log p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [sqrt_eq_rpow,mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1/2))
  have hlim : Tendsto (fun p : ℝ => ((π/4)*hypergeometricF p)*
      (sqrt p-(1/π)*(sqrt p*log p))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using (hF.const_mul (π/4)).mul (hs.sub (hlog.const_mul (1/π)))
  apply squeeze_zero' _ _ hlim
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with p hp
    exact spatialZOne_nonneg hp
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with p hp
    exact spatialZOne_left_envelope hp

private theorem spatialWeight_left_limit : Tendsto spatialWeight (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hC : Continuous spatialWeight := by unfold spatialWeight; fun_prop
  have h := hC.continuousAt (x := (0:ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simpa only [spatialWeight,zero_mul,sqrt_zero] using h

private theorem spatialZOne_scaled_derivative_left_limit :
    Tendsto (fun p : ℝ => spatialWeight p^2*deriv spatialZOne p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (spatialZOne_left_limit.div_const 2).add (spatialWeight_left_limit.div_const 4)
  simp only [zero_div,add_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with p hp
  rw [Real.norm_eq_abs]
  exact spatialZOne_weighted_first_bound hp

private theorem spatialDirichletGreen_left_scaled_formula {s p : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) s) :
    spatialDirichletGreen s p = spatialWeight p^2*
      (4*π*regularSolution.firstDerivative p*spatialDirichletLeft (1-s)) := by
  have hSq : spatialWeight p^2=p*(1-p) :=
    sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr (hp.2.trans hs.2).le))
  rw [spatialDirichletGreen,min_eq_right hp.2.le,max_eq_left hp.2.le,hSq]
  conv_lhs => unfold spatialDirichletLeft
  unfold spatialDirichletLeft
  ring

theorem spatialGreenBoundary_left_endpoint {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    Tendsto (spatialGreenBoundary s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let L (p : ℝ) := 4*π*regularSolution.firstDerivative p*spatialDirichletLeft (1-s)
  let M (p : ℝ) := π*hypergeometricF p*spatialDirichletLeft (1-s)
  have hL : ContinuousAt L 0 := by
    exact (((F_second_derivative_series (p := 0) (by norm_num)).continuousAt).const_mul (4*π)).mul_const _
  have hM : ContinuousAt M 0 := by
    exact (((F_derivative_series (p := 0) (by norm_num)).continuousAt).const_mul π).mul_const _
  have hLL := hL.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hMM := hM.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hww := (spatialWeight_left_limit.pow 2)
  have h1 := ((spatialZOne_left_limit.mul (hww.mul hLL)).mul hMM)
  have h2 := (spatialZOne_scaled_derivative_left_limit.div_const 2).mul (hww.mul (hLL.pow 2))
  have h0 := h1.sub h2
  simp only [zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_div,sub_zero] at h0
  apply h0.congr'
  filter_upwards [Ioo_mem_nhdsGT hs.1] with p hp
  have hG := spatialDirichletGreen_left_scaled_formula hs hp
  have hD := (spatialDirichletGreen_hasDerivAt_left hp hs).deriv
  unfold spatialGreenBoundary
  rw [hG,hD]
  change _ = spatialZOne p*(spatialWeight p^2*L p)*M p-
    deriv spatialZOne p/2*(spatialWeight p^2*L p)^2
  ring

private theorem spatialReflection_tendsto :
    Tendsto (fun p : ℝ => 1-p) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hC : Continuous (fun p : ℝ => 1-p) := continuous_const.sub continuous_id
    simpa only [sub_self] using
      (hC.continuousAt (x := (1:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact sub_pos.mpr (show p<1 from hp)

theorem spatialZOne_right_limit : Tendsto spatialZOne (𝓝[<] (1:ℝ)) (𝓝 0) := by
  apply (spatialZOne_left_limit.comp spatialReflection_tendsto).congr'
  exact Filter.Eventually.of_forall spatialZOne_reflect

private theorem spatialZOne_derivative_reflect {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    deriv spatialZOne (1-p) = -deriv spatialZOne p := by
  have hd := (spatialZOne_differentiableAt (reflect_mem hp)).hasDerivAt.comp p
    ((hasDerivAt_id p).const_sub 1)
  have he : (spatialZOne ∘ fun q => 1-q)=spatialZOne := funext spatialZOne_reflect
  rw [he] at hd
  have h := hd.deriv
  linarith

private theorem spatialDirichletGreen_derivative_reflect {s p : ℝ} (hs : s∈Ioo (0:ℝ) 1)
    (hp : p∈Ioo (0:ℝ) 1) (hne : p≠s) :
    deriv (spatialDirichletGreen (1-s)) (1-p) = -deriv (spatialDirichletGreen s) p := by
  have hn : 1-p≠1-s := by intro h; apply hne; linarith
  have hd := (spatialDirichletGreen_differentiableAt (reflect_mem hs) (reflect_mem hp) hn).hasDerivAt.comp p
    ((hasDerivAt_id p).const_sub 1)
  have he : ((spatialDirichletGreen (1-s)) ∘ fun q => 1-q)=spatialDirichletGreen s :=
    funext (spatialDirichletGreen_reflect s)
  rw [he] at hd
  have h := hd.deriv
  linarith

private theorem spatialGreenBoundary_reflect {s p : ℝ} (hs : s∈Ioo (0:ℝ) 1)
    (hp : p∈Ioo (0:ℝ) 1) (hne : p≠s) :
    spatialGreenBoundary (1-s) (1-p) = -spatialGreenBoundary s p := by
  simp only [spatialGreenBoundary,spatialZOne_reflect,spatialDirichletGreen_reflect,
    spatialZOne_derivative_reflect hp,spatialDirichletGreen_derivative_reflect hs hp hne]
  ring

theorem spatialGreenBoundary_right_endpoint {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    Tendsto (spatialGreenBoundary s) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have h := ((spatialGreenBoundary_left_endpoint (reflect_mem hs)).comp spatialReflection_tendsto).neg
  simp only [neg_zero] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsLT hs.2] with p hp
  change -spatialGreenBoundary (1-s) (1-p) = spatialGreenBoundary s p
  rw [spatialGreenBoundary_reflect hs ⟨hs.1.trans hp.1,hp.2⟩ hp.1.ne',neg_neg]

end
end PersymmetricExtremals.Chains.SineContinuum
