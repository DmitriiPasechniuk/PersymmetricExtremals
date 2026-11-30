import PersymmetricExtremals.Chains.SineContinuum.AxisModeCorner
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Filter Set
open scoped Topology

noncomputable section

theorem axisPsiOne_normalized_tendsto :
    Tendsto (fun u : ℝ => axisPsiOne u/sqrt u) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨C,hC,h⟩ := axisPsiOne_corner
  apply (tendsto_iff_dist_tendsto_zero).2
  refine squeeze_zero' (g := fun u => C*u^2) (Eventually.of_forall (fun _ => dist_nonneg)) ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u hu
    simpa only [Real.dist_eq] using h u hu
  · have hId : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] using (hId.pow 2).const_mul C

theorem axisPsiTwo_normalized_error_tendsto :
    Tendsto (fun u : ℝ => axisPsiTwo u/sqrt u-(1/π)*log (64/u^2)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ,hδ,C,hC,h⟩ := axisPsiTwo_corner
  apply (tendsto_iff_dist_tendsto_zero).2
  refine squeeze_zero' (g := fun u => C*u) (Eventually.of_forall (fun _ => dist_nonneg)) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (show (0:ℝ)<1 by norm_num))] with u hu
    have hu₁ : u≤1 := hu.2.le.trans (min_le_right _ _)
    have huδ : u∈Ioo 0 δ := ⟨hu.1,hu.2.trans_le (min_le_left _ _)⟩
    have hL := log_le_sub_one_of_pos (inv_pos.mpr hu.1)
    rw [log_inv] at hL
    have hLog : |log u|≤u⁻¹ := by
      rw [abs_of_nonpos (log_nonpos hu.1.le hu₁)]
      linarith only [hL]
    have hE := mul_le_mul_of_nonneg_left hLog (show (0:ℝ)≤C*u^2 by positivity)
    rw [show C*u^2*u⁻¹=C*u by field_simp [hu.1.ne'] ] at hE
    simpa only [dist_zero_right,Real.norm_eq_abs] using (h u huδ).trans hE
  · have hId : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using hId.const_mul C

theorem axisPsiTwo_normalized_atTop :
    Tendsto (fun u : ℝ => axisPsiTwo u/sqrt u) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro B
  have hLimit := axisPsiTwo_normalized_error_tendsto
  have he : ∀ᶠ u : ℝ in 𝓝[>] 0, -1<axisPsiTwo u/sqrt u-(1/π)*log (64/u^2) :=
    hLimit.eventually (Ioi_mem_nhds (by norm_num))
  have hLog : ∀ᶠ u : ℝ in 𝓝[>] 0, log u≤(log 64-π*(B+1))/2 :=
    tendsto_atBot.1 tendsto_log_nhdsGT_zero _
  filter_upwards [he,hLog,(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)] with u he hu hu₀
  have hR : log (64/u^2)=log 64-2*log u := by
    rw [log_div (by norm_num) (pow_ne_zero 2 (ne_of_gt (show 0<u from hu₀))),log_pow]
    norm_num
  have hBest : B+1≤(1/π)*log (64/u^2) := by
    rw [one_div,mul_comm,← div_eq_mul_inv,le_div_iff₀ pi_pos,hR]
    linarith only [hu]
  linarith only [he,hBest]

private def axisModeWronskian (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  f u*deriv g u-deriv f u*g u

private theorem axisModeWronskian_const {f g : ℝ → ℝ}
    (hf : AxisSecondOrderEquation axisPotential f) (hg : AxisSecondOrderEquation axisPotential g)
    {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    axisModeWronskian f g u=axisModeWronskian f g v := by
  have hD {t : ℝ} (ht : t∈Ioi (0:ℝ)) : HasDerivAt (axisModeWronskian f g) 0 t := by
    have he := (((hf t ht).1.hasDerivAt).mul (hg t ht).2).sub
      ((hf t ht).2.mul (hg t ht).1.hasDerivAt)
    apply he.congr_deriv
    ring
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (fun t ht => (hD ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hD ht).deriv) hu hv

/-- The two imaginary-axis modes span every solution of the zero-mode equation. -/
theorem axisZeroMode_span {f : ℝ → ℝ} (hf : AxisSecondOrderEquation axisPotential f) :
    ∃ a b : ℝ, ∀ u>0, f u=a*axisPsiOne u+b*axisPsiTwo u := by
  let a := -(π/2)*axisModeWronskian f axisPsiTwo 1
  let b := -(π/2)*axisModeWronskian axisPsiOne f 1
  refine ⟨a,b,?_⟩
  intro u hu
  dsimp only [a,b]
  rw [← axisModeWronskian_const hf axisPsiTwo_secondOrder hu zero_lt_one,
    ← axisModeWronskian_const axisPsiOne_secondOrder hf hu zero_lt_one]
  have hW : axisModeWronskian axisPsiOne axisPsiTwo u= -2/π := axisZeroMode_wronskian hu
  calc
    f u = (-(π/2))*(f u*axisModeWronskian axisPsiOne axisPsiTwo u) := by
      rw [hW]
      field_simp [pi_ne_zero]
    _ = _ := by unfold axisModeWronskian; ring

/-- A zero-mode solution with remainder `o(√u)` vanishes on the imaginary axis. -/
theorem axisZeroMode_eq_zero_of_small {f : ℝ → ℝ}
    (hf : AxisSecondOrderEquation axisPotential f)
    (hsmall : Tendsto (fun u : ℝ => f u/sqrt u) (𝓝[>] 0) (𝓝 0)) :
    ∀ u>0, f u=0 := by
  obtain ⟨a,b,hEq⟩ := axisZeroMode_span hf
  have hY : Tendsto (fun u : ℝ => a*(axisPsiOne u/sqrt u)) (𝓝[>] 0) (𝓝 a) := by
    simpa only [mul_one] using axisPsiOne_normalized_tendsto.const_mul a
  have hbL : Tendsto (fun u : ℝ => b*(axisPsiTwo u/sqrt u)) (𝓝[>] 0) (𝓝 (-a)) := by
    have h := hsmall.sub hY
    rw [zero_sub] at h
    apply h.congr'
    filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)] with u hu
    rw [hEq u hu]
    ring
  have hb : b=0 := by
    by_contra hb
    have hb' : Tendsto (fun u : ℝ => axisPsiTwo u/sqrt u) (𝓝[>] 0) (𝓝 ((-a)/b)) := by
      have h := hbL.div_const b
      simpa only [mul_div_cancel_left₀ _ hb] using h
    exact not_tendsto_nhds_of_tendsto_atTop axisPsiTwo_normalized_atTop _ hb'
  have ha : a=0 := by
    have h := hsmall.congr' (show (fun u : ℝ => f u/sqrt u) =ᶠ[𝓝[>] 0]
        (fun u => a*(axisPsiOne u/sqrt u)) by
      filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)] with u hu
      simp only [hEq u hu,hb,zero_mul,add_zero,mul_div_assoc])
    exact tendsto_nhds_unique hY h
  intro u hu
  simp only [hEq u hu,ha,hb,zero_mul,add_zero]

end
end PersymmetricExtremals.Chains.SineContinuum
