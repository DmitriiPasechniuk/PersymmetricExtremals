import PersymmetricExtremals.Chains.SineContinuum.Hypergeometric
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section

/-- The parameter plane of the Euler integral, with the ray from one removed. -/
def ellipticEulerDomain : Set ℂ := {z | z.re < 1 ∨ z.im ≠ 0}

theorem ellipticEulerDomain_isOpen : IsOpen ellipticEulerDomain := by
  unfold ellipticEulerDomain
  exact (isOpen_lt continuous_re continuous_const).union
    (isClosed_eq continuous_im continuous_const).isOpen_compl

private def eulerRadicand (z : ℂ) (θ : ℝ) : ℂ :=
  1 - z * (Real.sin θ ^ 2 : ℝ)

private theorem eulerRadicand_mem_slit {z : ℂ} (hz : z ∈ ellipticEulerDomain) (θ : ℝ) :
    eulerRadicand z θ ∈ Complex.slitPlane := by
  have ht : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have ht₁ : Real.sin θ ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
  rw [Complex.mem_slitPlane_iff]
  by_cases ht₀ : Real.sin θ ^ 2 = 0
  · left
    simp [eulerRadicand, ht₀]
  rcases hz with hre | him
  · left
    simp only [eulerRadicand, sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    by_cases he : 0 ≤ z.re
    · exact sub_pos.mpr ((mul_le_of_le_one_right he ht₁).trans_lt hre)
    · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge he) ht).trans_lt zero_lt_one)
  · right
    simp only [eulerRadicand, sub_im, one_im, mul_im, ofReal_im, ofReal_re, mul_zero,
      zero_add, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero him ht₀)

private theorem eulerSqrt_ne_zero {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.sqrt z ≠ 0 :=
  (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num : (2:ℂ)⁻¹ ≠ 0)).2
    (Complex.slitPlane_ne_zero hz)

private def eulerKernel (z : ℂ) (θ : ℝ) : ℂ := (Complex.sqrt (eulerRadicand z θ))⁻¹

private def eulerKernelDeriv (z : ℂ) (θ : ℝ) : ℂ :=
  (Real.sin θ ^ 2 : ℝ) / (2 * Complex.sqrt (eulerRadicand z θ) ^ 3)

private theorem eulerKernel_hasDerivAt {z : ℂ} (hz : z ∈ ellipticEulerDomain) (θ : ℝ) :
    HasDerivAt (fun w => eulerKernel w θ) (eulerKernelDeriv z θ) z := by
  have hs := eulerRadicand_mem_slit hz θ
  have hr : HasDerivAt (fun w => eulerRadicand w θ) (-(Real.sin θ ^ 2 : ℝ)) z := by
    have ht : HasDerivAt (fun w : ℂ => w * (Real.sin θ ^ 2 : ℝ))
        ((Real.sin θ ^ 2 : ℝ):ℂ) z := by
      simpa only [id, one_mul] using
        (hasDerivAt_id z).mul_const ((Real.sin θ ^ 2 : ℝ) : ℂ)
    exact ht.const_sub 1
  have hn := eulerSqrt_ne_zero hs
  have hd := (Complex.hasDerivAt_sqrt hs).comp z hr
  refine (hd.inv hn).congr_deriv ?_
  unfold eulerKernelDeriv
  rw [show (-1 / 2 : ℂ) = -(2⁻¹) by norm_num, Complex.cpow_neg, ← Complex.sqrt]
  simp only [Function.comp_apply]
  field_simp [hn]

private theorem eulerKernelDeriv_continuousOn (s : Set ℂ) (hs : s ⊆ ellipticEulerDomain) :
    ContinuousOn (Function.uncurry eulerKernelDeriv) (s ×ˢ (univ : Set ℝ)) := by
  have hrad : Continuous (Function.uncurry eulerRadicand) := by
    unfold Function.uncurry eulerRadicand
    fun_prop
  have hsub := fun p (hp : p ∈ s ×ˢ (univ : Set ℝ)) => eulerRadicand_mem_slit (hs hp.1) p.2
  have h := Complex.continuousOn_sqrt.comp hrad.continuousOn hsub
  unfold eulerKernelDeriv Function.uncurry
  refine (by fun_prop : ContinuousOn (fun p : ℂ × ℝ => ((Real.sin p.2 ^ 2 : ℝ) : ℂ)) _).div
    (continuousOn_const.mul (h.pow 3)) ?_
  intro p hp
  have hn := eulerSqrt_ne_zero (hsub p hp)
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)

/-- Euler's complex integral for `F = ₂F₁(1/2,1/2;1;z)` on the slit parameter plane. -/
def complexEllipticF (z : ℂ) : ℂ :=
  (2 / (Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(Real.pi / 2), eulerKernel z θ

theorem complexEllipticF_angle (z : ℂ) :
    complexEllipticF z = (2/(Real.pi:ℂ)) * ∫ θ in (0:ℝ)..(Real.pi/2),
      (Complex.sqrt (1-z*(Real.sin θ^2:ℝ)))⁻¹ := rfl

private theorem eulerSqrt_slice_continuous {z : ℂ} (hz : z ∈ ellipticEulerDomain) :
    Continuous (fun t : ℝ => Complex.sqrt (eulerRadicand z t)) := by
  have hc : Continuous (eulerRadicand z) := by unfold eulerRadicand; fun_prop
  exact Complex.continuousOn_sqrt.comp_continuous hc (eulerRadicand_mem_slit hz)

private theorem eulerKernel_slice_continuous {z : ℂ} (hz : z ∈ ellipticEulerDomain) :
    Continuous (eulerKernel z) :=
  (eulerSqrt_slice_continuous hz).inv₀ fun θ => eulerSqrt_ne_zero (eulerRadicand_mem_slit hz θ)

set_option maxHeartbeats 600000 in
theorem complexEllipticF_hasDerivAt {z : ℂ} (hz : z ∈ ellipticEulerDomain) :
    HasDerivAt complexEllipticF
      ((2 / (Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(Real.pi / 2), eulerKernelDeriv z θ) z := by
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (ellipticEulerDomain_isOpen.mem_nhds hz)
  let s : Set ℂ := Metric.closedBall z (r / 2)
  have hs : s ⊆ ellipticEulerDomain := (Metric.closedBall_subset_ball (by linarith)).trans hBall
  have hr' : 0 < r / 2 := half_pos hr
  have hsZ : s ∈ 𝓝 z := Metric.closedBall_mem_nhds z hr'
  have hzS : z ∈ s := Metric.mem_closedBall_self hr'.le
  let L := Real.pi / 2
  have h0 : 0 ≤ L := by dsimp [L]; positivity
  have hker (w : ℂ) (hw : w ∈ s) : IntervalIntegrable (eulerKernel w) volume 0 L :=
    (eulerKernel_slice_continuous (hs hw)).intervalIntegrable _ _
  have hKD := eulerKernelDeriv_continuousOn s hs
  have hD : Continuous (eulerKernelDeriv z) := by
    have hA : Continuous (fun θ : ℝ => ((Real.sin θ ^ 2 : ℝ) : ℂ)) := by fun_prop
    have hB := (eulerSqrt_slice_continuous hz).pow 3
    exact hA.div (continuous_const.mul hB) fun θ =>
      mul_ne_zero (by norm_num) (pow_ne_zero _ (eulerSqrt_ne_zero (eulerRadicand_mem_slit hz θ)))
  have hc : IsCompact (s ×ˢ Icc 0 L) := (isCompact_closedBall z (r / 2)).prod isCompact_Icc
  have hKD' : ContinuousOn (fun p : ℂ × ℝ => ‖eulerKernelDeriv p.1 p.2‖) (s ×ˢ Icc 0 L) := by
    exact hKD.norm.mono (fun p hp => ⟨hp.1, mem_univ _⟩)
  obtain ⟨M, hM⟩ := hc.bddAbove_image hKD'
  have hm : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (eulerKernel w) (volume.restrict (Ι 0 L)) := by
    filter_upwards [show ∀ᶠ w in 𝓝 z, w ∈ s from hsZ] with w hw
    exact (hker w hw).def'.aestronglyMeasurable
  have hmD : AEStronglyMeasurable (eulerKernelDeriv z) (volume.restrict (Ι 0 L)) :=
    (hD.intervalIntegrable (0:ℝ) L).def'.aestronglyMeasurable
  have hsub : Ι (0 : ℝ) L ⊆ Icc 0 L := by
    rw [uIoc_of_le h0]
    exact Ioc_subset_Icc_self
  have hM' (w : ℂ) (θ : ℝ) (hw : w∈s) (hθ : θ∈Icc 0 L) :
      ‖eulerKernelDeriv w θ‖≤M := by
    apply hM
    exact ⟨(w,θ),⟨hw,hθ⟩,rfl⟩
  have hb : ∀ᵐ θ ∂volume, θ ∈ Ι (0:ℝ) L → ∀ w ∈ s, ‖eulerKernelDeriv w θ‖ ≤ M := by
    apply Filter.Eventually.of_forall
    intro θ hθ w hw
    exact hM' w θ hw (hsub hθ)
  have hdiff : ∀ᵐ θ ∂volume, θ ∈ Ι (0:ℝ) L → ∀ w ∈ s,
      HasDerivAt (fun u => eulerKernel u θ) (eulerKernelDeriv w θ) w :=
    Eventually.of_forall fun θ _ w hw => eulerKernel_hasDerivAt (hs hw) θ
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := eulerKernel) (F' := eulerKernelDeriv) (s := s) (bound := fun _ => M) (μ := volume)
    hsZ hm (hker z hzS) hmD hb intervalIntegrable_const hdiff
  unfold complexEllipticF
  exact hd.2.const_mul (2/(Real.pi:ℂ))

theorem complexEllipticF_analyticOnNhd : AnalyticOnNhd ℂ complexEllipticF ellipticEulerDomain :=
  (show DifferentiableOn ℂ complexEllipticF ellipticEulerDomain from
    fun _ hz => (complexEllipticF_hasDerivAt hz).differentiableAt.differentiableWithinAt)
    |>.analyticOnNhd ellipticEulerDomain_isOpen

theorem complexEllipticF_ofReal {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    complexEllipticF (x : ℂ) = (hypergeometricF x : ℂ) := by
  have he (θ : ℝ) : eulerKernel (x : ℂ) θ = ((1 / Real.sqrt (1 - x * Real.sin θ ^ 2) : ℝ) : ℂ) := by
    have hs : Real.sin θ ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
    have hn : 0 ≤ 1 - x * Real.sin θ ^ 2 :=
      sub_nonneg.mpr ((mul_le_of_le_one_right h0 hs).trans h1.le)
    have hR : eulerRadicand (x:ℂ) θ = ((1-x*Real.sin θ^2:ℝ):ℂ) := by
      unfold eulerRadicand
      push_cast
      rfl
    have hS : Complex.sqrt ((1-x*Real.sin θ^2:ℝ):ℂ) =
        (Real.sqrt (1-x*Real.sin θ^2):ℂ) := by
      unfold Complex.sqrt
      have h := (Complex.ofReal_cpow hn (1 / 2 : ℝ)).symm
      rw [← Real.sqrt_eq_rpow] at h
      norm_num at h ⊢
      exact h
    simp only [eulerKernel, hR, hS, ofReal_inv, one_div]
  simp_rw [complexEllipticF, he, intervalIntegral.integral_ofReal]
  change _ * (Chains.SineJacobi.ellipticK x : ℂ) = _
  rw [ellipticK_parameter_eq_F h0 h1]
  push_cast
  field_simp [Real.pi_ne_zero]

end
end PersymmetricExtremals.Chains.SineContinuum
