import PersymmetricExtremals.Chains.SineContinuum.FerrersLegendreEquation
import PersymmetricExtremals.Chains.SineContinuum.AxisLegendreMode
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The real-angle modes used in the biorthogonality calculation of Lemma 6.2. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set Filter
open scoped Topology

private def rootSin (θ : ℝ) : ℝ := sqrt (sin θ)

private theorem rootSin_deriv {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt rootSin (rootSin θ*cos θ/(2*sin θ)) θ := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have he := (hasDerivAt_sin θ).sqrt hs.ne'
  have h : HasDerivAt rootSin _ θ := he
  apply h.congr_deriv
  dsimp [rootSin]
  field_simp [hs.ne', (sqrt_pos_of_pos hs).ne']
  rw [sq_sqrt hs.le]

private theorem rootSin_second {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (deriv rootSin) (rootSin θ*(-1/4-1/(4*sin θ^2))) θ := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have h := ((rootSin_deriv hθ).mul (hasDerivAt_cos θ)).div
    ((hasDerivAt_sin θ).const_mul 2) (mul_ne_zero (by norm_num) hs.ne')
  have hN : ∀ᶠ t in 𝓝 θ, t ∈ Ioo 0 π := Ioo_mem_nhds hθ.1 hθ.2
  have E := hN.mono (fun _ ht => (rootSin_deriv ht).deriv)
  apply (h.congr_of_eventuallyEq E).congr_deriv
  simp only [Pi.mul_apply]
  field_simp [hs.ne']
  linear_combination -(4:ℝ)*rootSin θ*sin_sq_add_cos_sq θ

/-- The real-angle transformation of a Legendre function. -/
def legendreAnglePullback (q : ℝ → ℝ) (θ : ℝ) : ℝ := rootSin θ*q (cos θ)

def ferrersFirstAngle (n : ℕ) : ℝ → ℝ := legendreAnglePullback (legendre n)

def ferrersSecondAngle (n : ℕ) : ℝ → ℝ := legendreAnglePullback (ferrersLegendreQ n)

private theorem angle_cos_mem {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : cos θ ∈ Ioo (-1:ℝ) 1 := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hh := sin_sq_add_cos_sq θ
  constructor <;> nlinarith [mul_self_pos.mpr hs.ne']

private theorem angle_deriv (q : ℝ → ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hq : DifferentiableAt ℝ q (cos θ)) :
    HasDerivAt (legendreAnglePullback q)
      (deriv rootSin θ*q (cos θ)+rootSin θ*(deriv q (cos θ)*(-sin θ))) θ := by
  have hS := rootSin_deriv hθ
  rw [hS.deriv]
  exact hS.mul (hq.hasDerivAt.comp θ (hasDerivAt_cos θ))

private theorem angle_solve (n : ℕ) (q : ℝ → ℝ)
    (h₁ : ∀ x ∈ Ioo (-1:ℝ) 1, DifferentiableAt ℝ q x)
    (h₂ : ∀ x ∈ Ioo (-1:ℝ) 1, DifferentiableAt ℝ (deriv q) x)
    (hEq : ∀ x ∈ Ioo (-1:ℝ) 1,
      (1-x^2)*deriv (deriv q) x-2*x*deriv q x+(n:ℝ)*(n+1)*q x=0)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (deriv (legendreAnglePullback q))
      (-(((n:ℝ)+1/2)^2+1/(4*sin θ^2))*legendreAnglePullback q θ) θ := by
  have hcos := angle_cos_mem hθ
  have hS := rootSin_deriv hθ
  have hS₂ := rootSin_second hθ
  have hq := (h₁ _ hcos).hasDerivAt.comp θ (hasDerivAt_cos θ)
  have hq₁ := (h₂ _ hcos).hasDerivAt.comp θ (hasDerivAt_cos θ)
  have hN : ∀ᶠ t in 𝓝 θ, t ∈ Ioo 0 π := Ioo_mem_nhds hθ.1 hθ.2
  have E := hN.mono (fun _ ht => (angle_deriv q ht (h₁ _ (angle_cos_mem ht))).deriv)
  have h := (hS₂.mul hq).add (hS.mul (hq₁.mul (hasDerivAt_sin θ).neg))
  apply (h.congr_of_eventuallyEq E).congr_deriv
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have he : sin θ^2*deriv (deriv q) (cos θ)-2*cos θ*deriv q (cos θ) =
      -(n:ℝ)*(n+1)*q (cos θ) := by
    have hEq' := hEq (cos θ) hcos
    rw [show 1-cos θ^2=sin θ^2 by linarith [sin_sq_add_cos_sq θ]] at hEq'
    linarith
  rw [hS.deriv]
  unfold legendreAnglePullback
  simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply]
  calc
    _ = rootSin θ*(-1/4-1/(4*sin θ^2))*q (cos θ) +
          rootSin θ*(sin θ^2*deriv (deriv q) (cos θ)-2*cos θ*deriv q (cos θ)) := by
      field_simp [hs.ne']
      ring
    _ = _ := by rw [he]; ring

theorem ferrersFirstAngle_second (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (deriv (ferrersFirstAngle n))
      (-(((n:ℝ)+1/2)^2+1/(4*sin θ^2))*ferrersFirstAngle n θ) θ := by
  have he : deriv (legendre n) = legendre₁ n := funext fun t => (legendre_derivative n t).deriv
  unfold ferrersFirstAngle
  refine angle_solve n (legendre n) (fun t _ => (legendre_derivative n t).differentiableAt) ?_ ?_ hθ
  · rw [he]
    exact fun t _ => (legendre₁_derivative n t).differentiableAt
  · intro t _
    rw [he, (legendre₁_derivative n t).deriv]
    exact legendre_ode n t

theorem ferrersSecondAngle_second (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (deriv (ferrersSecondAngle n))
      (-(((n:ℝ)+1/2)^2+1/(4*sin θ^2))*ferrersSecondAngle n θ) θ := by
  unfold ferrersSecondAngle
  exact angle_solve n (ferrersLegendreQ n)
    (fun _ hx => (ferrersLegendreQ_hasDerivAt n hx).differentiableAt)
    (fun _ hx => (ferrersLegendreQ_deriv_hasDerivAt n hx).differentiableAt)
    (fun _ hx => ferrersLegendreQ_equation n hx) hθ

theorem ferrersAngle_wronskian (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    ferrersFirstAngle n θ*deriv (ferrersSecondAngle n) θ -
      deriv (ferrersFirstAngle n) θ*ferrersSecondAngle n θ = -1 := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hcos := angle_cos_mem hθ
  have hP := angle_deriv (legendre n) hθ (legendre_derivative n (cos θ)).differentiableAt
  have hQ := angle_deriv (ferrersLegendreQ n) hθ (ferrersLegendreQ_hasDerivAt n hcos).differentiableAt
  have he := ferrersLegendre_wronskian n hcos
  rw [show 1-cos θ^2=sin θ^2 by linarith [sin_sq_add_cos_sq θ]] at he
  unfold ferrersFirstAngle ferrersSecondAngle
  rw [hP.deriv,hQ.deriv]
  unfold legendreAnglePullback
  calc
    _ = -rootSin θ^2*sin θ*(legendre n (cos θ)*deriv (ferrersLegendreQ n) (cos θ) -
        deriv (legendre n) (cos θ)*ferrersLegendreQ n (cos θ)) := by ring
    _ = _ := by
      rw [he, show rootSin θ^2=sin θ from sq_sqrt hs.le]
      field_simp [hs.ne']

end

end PersymmetricExtremals.Chains.SineContinuum
