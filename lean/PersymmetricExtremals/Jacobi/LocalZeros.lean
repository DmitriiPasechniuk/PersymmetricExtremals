import PersymmetricExtremals.Jacobi.ZeroTransfer
import PersymmetricExtremals.Jacobi.AnalyticStability
import Mathlib.Analysis.Calculus.MeanValue

/-! The scaled Jacobi family is eventually injective on one complex
disk around each simple Bessel zero. That disk eventually
contains exactly one complex zero, and the zero is real.
Source: a quantitative mean-value argument, the Weierstrass
derivative theorem and the real sign-change transfer.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Complex Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- A complex function whose derivative stays closer to a fixed nonzero scalar than that scalar's norm is injective on the convex domain.
-/
theorem injective_on_of_deriv_close {f dF : ℂ → ℂ} {S : Set ℂ} {d : ℂ} {C : ℝ}
    (hS : Convex ℝ S) (hf : ∀ z∈S,HasDerivAt f (dF z) z)
    (hbound : ∀ z∈S,‖dF z-d‖≤C) (hC : C<‖d‖) : InjOn f S := by
  intro x hx y hy heq
  have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => ((hf z hz).sub ((hasDerivAt_id z).const_mul d)).hasDerivWithinAt)
    (by simpa only [mul_one] using hbound) hx hy
  change ‖(f y-d*y)-(f x-d*x)‖≤C*‖y-x‖ at h
  have he : (f y-d*y)-(f x-d*x)= -d*(y-x) := by rw [heq]; ring
  rw [he,norm_mul,norm_neg] at h
  have hz : ‖y-x‖=0 := by nlinarith [norm_nonneg (y-x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

/-- Near every simple complex Bessel zero, the scaled Jacobi functions are eventually injective on one fixed closed disk.
-/
theorem scaled_injective_near_zero {a b z : ℂ} (ha : -1<a.re)
    (hz : PersymmetricExtremals.Bessel.normalized a z=0) :
    ∃ r:ℝ,0<r ∧ ∀ᶠ n:ℕ in atTop,
      InjOn (fun w : ℂ => normalized a b n (1-w/(2*(n:ℂ)^2))) (Metric.closedBall z r) := by
  let d := deriv (PersymmetricExtremals.Bessel.normalized a) z
  have hd : 0<‖d‖ := norm_pos_iff.mpr (PersymmetricExtremals.Bessel.normalized_zero_simple ha hz)
  have hD := (PersymmetricExtremals.Bessel.normalized_analytic a z).deriv.continuousAt
  have hN : ∀ᶠ w in 𝓝 z,‖deriv (PersymmetricExtremals.Bessel.normalized a) w-d‖<‖d‖/4 := by
    have h := (hD.sub_const d).norm.eventually (Iio_mem_nhds (show ‖d-d‖<‖d‖/4 by
      rw [sub_self,norm_zero]
      positivity))
    exact h
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hN
  refine ⟨r,hr,?_⟩
  have hU := mehler_heine_deriv_uniform (b := b) ha (isCompact_closedBall z r)
  have herror := (Metric.tendstoUniformlyOn_iff.mp hU) (‖d‖/4) (by positivity)
  filter_upwards [herror] with n hn
  apply injective_on_of_deriv_close
    (dF := deriv (fun v : ℂ => normalized a b n (1-v/(2*(n:ℂ)^2))))
    (d := d) (C := ‖d‖/2) (convex_closedBall z r) ?_ ?_ (by linarith)
  · intro w _
    have harg : DifferentiableAt ℂ (fun v : ℂ => 1-v/(2*(n:ℂ)^2)) w := by fun_prop
    have hcomp := (normalized_analytic a b n (1-w/(2*(n:ℂ)^2))).differentiableAt.comp w harg
    exact hcomp.hasDerivAt
  · intro w hw
    have he : ‖deriv (fun v : ℂ => normalized a b n (1-v/(2*(n:ℂ)^2))) w-
        deriv (PersymmetricExtremals.Bessel.normalized a) w‖<‖d‖/4 := by
      simpa only [dist_eq_norm,norm_sub_rev] using hn w hw
    have ht := norm_add_le
      (deriv (fun v : ℂ => normalized a b n (1-v/(2*(n:ℂ)^2))) w-
        deriv (PersymmetricExtremals.Bessel.normalized a) w)
      (deriv (PersymmetricExtremals.Bessel.normalized a) w-d)
    rw [sub_add_sub_cancel] at ht
    have hb : ‖deriv (PersymmetricExtremals.Bessel.normalized a) w-d‖<‖d‖/4 := hball hw
    linarith

end
end PersymmetricExtremals.Jacobi
