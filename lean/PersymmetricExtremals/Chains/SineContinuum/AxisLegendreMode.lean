import PersymmetricExtremals.Chains.SineContinuum.Appell
import PersymmetricExtremals.Chains.SineContinuum.RealLegendreQ
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace PersymmetricExtremals.Chains.SineContinuum

open Filter Set Real
open scoped Topology

noncomputable section

private def rootSinh (u : ℝ) : ℝ := sqrt (sinh u)

private theorem rootSinh_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt rootSinh (rootSinh u * cosh u / (2*sinh u)) u := by
  have hs := sinh_pos_iff.mpr hu
  have h : HasDerivAt rootSinh _ u :=
    (hasDerivAt_sqrt hs.ne').comp u (hasDerivAt_sinh u)
  convert h using 1
  dsimp [rootSinh]
  field_simp [hs.ne', (sqrt_pos.mpr hs).ne']
  exact sq_sqrt hs.le

private theorem rootSinh_hasDerivAt_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv rootSinh) (rootSinh u * (1/4 - 1/(4*sinh u^2))) u := by
  have hs := sinh_pos_iff.mpr hu
  have h := ((rootSinh_hasDerivAt hu).mul (hasDerivAt_cosh u)).div
      ((hasDerivAt_sinh u).const_mul 2) (mul_ne_zero (by norm_num) hs.ne')
  have E : deriv rootSinh =ᶠ[𝓝 u] fun v => rootSinh v * cosh v / (2*sinh v) :=
    (show ∀ᶠ v in 𝓝 u, 0 < v from Ioi_mem_nhds hu).mono
      (fun _ hv => (rootSinh_hasDerivAt hv).deriv)
  convert h.congr_of_eventuallyEq E using 1
  let A := rootSinh u
  change A * (1/4 - 1/(4*sinh u^2)) =
    (((A*cosh u/(2*sinh u))*cosh u + A*sinh u)*(2*sinh u) - A*cosh u*(2*cosh u)) /
      (2*sinh u)^2
  field_simp [hs.ne']
  linear_combination 4 * A * cosh_sq_sub_sinh_sq u

/-- The Legendre mode on the imaginary axis in the proof of Lemma 6.2. -/
def axisLegendreMode (n : ℕ) (u : ℝ) : ℝ := rootSinh u * realLegendreQ n (cosh u)

private theorem axisLegendreMode_hasDerivAt (n : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (axisLegendreMode n)
      (deriv rootSinh u * realLegendreQ n (cosh u) +
        rootSinh u * (deriv (realLegendreQ n) (cosh u) * sinh u)) u := by
  have hA := rootSinh_hasDerivAt hu
  have hq := (realLegendreQ_hasDerivAt n (one_lt_cosh.mpr hu.ne')).differentiableAt.hasDerivAt
  rw [hA.deriv]
  exact hA.mul (hq.comp u (hasDerivAt_cosh u))

/-- The shifted hyperbolic ODE for `√(sinh u) Qₙ(cosh u)`. -/
theorem axisLegendreMode_secondOrder (n : ℕ) :
    AxisSecondOrderEquation (fun u => ((n:ℝ)+1/2)^2 + axisPotential u) (axisLegendreMode n) := by
  intro u hu
  have hA := rootSinh_hasDerivAt hu
  have hA₂ := rootSinh_hasDerivAt_deriv hu
  have hC := hasDerivAt_cosh u
  have hQ := (realLegendreQ_hasDerivAt n (one_lt_cosh.mpr hu.ne')).differentiableAt.hasDerivAt
  have hQ' := (realLegendreQ_hasDerivAt_deriv n (one_lt_cosh.mpr hu.ne')).differentiableAt.hasDerivAt
  have E : deriv (axisLegendreMode n) =ᶠ[𝓝 u] fun x =>
      deriv rootSinh x * realLegendreQ n (cosh x) +
        rootSinh x * (deriv (realLegendreQ n) (cosh x) * sinh x) :=
    (show ∀ᶠ x in 𝓝 u, 0 < x from Ioi_mem_nhds hu).mono
      (fun _ hx => (axisLegendreMode_hasDerivAt n hx).deriv)
  have h := (hA₂.mul (hQ.comp u hC)).add (hA.mul ((hQ'.comp u hC).mul (hasDerivAt_sinh u)))
  refine ⟨(axisLegendreMode_hasDerivAt n hu).differentiableAt, ?_⟩
  convert h.congr_of_eventuallyEq E using 1
  let A := rootSinh u
  let q := realLegendreQ n (cosh u)
  let q₁ := deriv (realLegendreQ n) (cosh u)
  let q₂ := deriv (deriv (realLegendreQ n)) (cosh u)
  have hs := sinh_pos_iff.mpr hu
  have hODE : sinh u ^ 2 * q₂ + 2*cosh u*q₁ = (n:ℝ)*(n+1)*q := by
    have h := realLegendreQ_ode n (one_lt_cosh.mpr hu.ne')
    change (1-cosh u ^ 2)*q₂ - 2*cosh u*q₁ + (n:ℝ)*(n+1)*q = 0 at h
    linear_combination -h - q₂ * cosh_sq_sub_sinh_sq u
  rw [hA.deriv]
  change (((n:ℝ)+1/2)^2 + axisPotential u) * (A*q) =
    (A*(1/4-1/(4*sinh u^2))*q + (A*cosh u/(2*sinh u))*(q₁*sinh u)) +
      ((A*cosh u/(2*sinh u))*(q₁*sinh u) + A*((q₂*sinh u)*sinh u + q₁*cosh u))
  unfold axisPotential
  calc
    _ = A*((n:ℝ)*(n+1)*q + (1/4-1/(4*sinh u^2))*q) := by ring
    _ = A*(sinh u^2*q₂ + 2*cosh u*q₁ + (1/4-1/(4*sinh u^2))*q) := by rw [hODE]
    _ = _ := by field_simp [hs.ne']; ring

/-- The squared transformed Legendre mode of §6.1. -/
def axisLegendreW (n : ℕ) (u : ℝ) : ℝ := axisLegendreMode n u ^ 2

theorem axisLegendreW_formula (n : ℕ) {u : ℝ} (hu : 0 < u) :
    axisLegendreW n u = sinh u * realLegendreQ n (cosh u)^2 := by
  unfold axisLegendreW axisLegendreMode rootSinh
  rw [mul_pow, sq_sqrt (sinh_pos_iff.mpr hu).le]

/-- The consecutive difference of imaginary-axis Legendre weights. -/
def axisLegendreD (n : ℕ) (u : ℝ) : ℝ := axisLegendreW n u - axisLegendreW (n+1) u

/-- Appell's equation for the Legendre weight in Appendix B.1. -/
theorem axisLegendreW_thirdOrder (n : ℕ) {u : ℝ} (hu : 0 < u) :
    axisThirdOrder (axisLegendreW n) u = 4 * ((n:ℝ)+1/2)^2 * deriv (axisLegendreW n) u := by
  have h := axisLegendreMode_secondOrder n
  unfold axisLegendreW
  simpa only [pow_two] using axisThirdOrder_ode_product (((n:ℝ)+1/2)^2) h h hu

end
end PersymmetricExtremals.Chains.SineContinuum
