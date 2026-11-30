import PersymmetricExtremals.Chains.SineContinuum.LegendreFormModes
import PersymmetricExtremals.Chains.SineContinuum.CanonicalGround
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace PersymmetricExtremals.Chains.SineContinuum.LegendreForm

open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section

/-- The angular Green kernel of Appendix A. -/
def kernel (s t : ℝ) : ℝ := (π/2) * leftMode (min s t) * rightMode (max s t)

/-- The energy density in the angular variable. -/
def energyDensity (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  sin s * ((deriv ψ s)^2 + (1/4)*(ψ s)^2)

/-- The weighted Legendre form in Appendix A. -/
def energy (ψ : ℝ → ℝ) : ℝ := ∫ s in 0..π, energyDensity ψ s

theorem kernel_diagonal (t : ℝ) : kernel t t = (π/2) * leftMode t * rightMode t := by
  simp [kernel]

theorem profile_eq_kernel {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    sineDensity t = (2/π) * sin (π*t) * kernel (π*t) (π*t) := by
  rw [sineDensity_eq_phi ht, phi_product, l_F ht, r_F ht, kernel_diagonal]
  have hsin := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1)
    (by nlinarith only [pi_pos, ht.2])
  simp only [leftMode, rightMode]
  rw [angularParameter_reflect, show angularParameter (π*t) = sineParameter t by rfl]
  have hs : sqrt (sin (π*t)) ^ 2 = sin (π*t) := sq_sqrt hsin.le
  field_simp [pi_ne_zero]
  linear_combination hypergeometricF (sineParameter t) *
    hypergeometricF (1 - sineParameter t) * hs

theorem kernel_derivative_jump {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) π) :
    HasDerivWithinAt (fun s => kernel s t) ((π/2)*leftFirst t*rightMode t) (Iic t) t ∧
    HasDerivWithinAt (fun s => kernel s t) ((π/2)*leftMode t*rightFirst t) (Ici t) t ∧
    sin t * ((π/2)*leftFirst t*rightMode t - (π/2)*leftMode t*rightFirst t) = 1 := by
  have hW := angular_wronskian ht
  refine ⟨?_, ?_, ?_⟩
  · apply (((leftMode_hasDerivAt ⟨ht.1.le, ht.2⟩).const_mul (π/2)).mul_const
      (rightMode t)).hasDerivWithinAt.congr
    · intro s hs
      have hst : s ≤ t := hs
      simp [kernel, min_eq_left hst, max_eq_right hst]
    · simp [kernel]
  · apply ((rightMode_hasDerivAt ⟨ht.1, ht.2.le⟩).const_mul
      ((π/2)*leftMode t)).hasDerivWithinAt.congr
    · intro s hs
      have hts : t ≤ s := hs
      simp [kernel, min_eq_right hts, max_eq_left hts]
    · simp [kernel]
  · field_simp [pi_ne_zero] at hW
    linear_combination hW / 2

private theorem energy_on_branch {a b : ℝ} {ψ f d : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt f (d s) s) (hc : ContinuousOn d (Icc a b))
    (hflux : ∀ s ∈ Ioo a b,
      HasDerivAt (fun x => sin x * d x) ((1/4)*sin s*f s) s)
    (heq : EqOn ψ f (Icc a b)) :
    IntervalIntegrable (energyDensity ψ) volume a b ∧
      (∫ s in a..b, energyDensity ψ s) =
        sin b * d b * f b - sin a * d a * f a := by
  let F : ℝ → ℝ := fun s => sin s * d s * f s
  let w : ℝ → ℝ := fun s => sin s * ((d s)^2+(1/4)*(f s)^2)
  have hcf : ContinuousOn f (Icc a b) := HasDerivAt.continuousOn hd
  have hcontF : ContinuousOn F (Icc a b) :=
    (continuous_sin.continuousOn.mul hc).mul hcf
  have hcontw : ContinuousOn w (Icc a b) :=
    continuous_sin.continuousOn.mul ((hc.pow 2).add (continuousOn_const.mul (hcf.pow 2)))
  have hi : IntervalIntegrable w volume a b := hcontw.intervalIntegrable_of_Icc hab
  have hEq : EqOn w (energyDensity ψ) (Ioo a b) := by
    intro s hs
    have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
    have he : ψ =ᶠ[𝓝 s] f :=
      (show ∀ᶠ x in 𝓝 s, x ∈ Icc a b from Icc_mem_nhds hs.1 hs.2).mono
        fun x hx => heq hx
    rw [energyDensity, heq hs', ((hd s hs').congr_of_eventuallyEq he).deriv]
  have hder : ∀ s ∈ Ioo a b, HasDerivAt F (w s) s := by
    intro s hs
    have h := (hflux s hs).mul (hd s ⟨hs.1.le, hs.2.le⟩)
    apply h.congr_deriv
    dsimp [w]
    ring
  refine ⟨hi.congr_uIoo (uIoo_of_le hab ▸ hEq), ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hab hEq.symm]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcontF hder hi

theorem kernel_energy {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) π) :
    IntervalIntegrable (energyDensity (fun s => kernel s t)) volume 0 π ∧
      energy (fun s => kernel s t) = kernel t t := by
  let A := (π/2)*rightMode t
  let B := (π/2)*leftMode t
  have hl := energy_on_branch (a := 0) (b := t) (ψ := fun s => kernel s t)
    (f := fun x => A * leftMode x) (d := fun x => A * leftFirst x) ht.1.le
    (fun s hs => (leftMode_hasDerivAt ⟨hs.1, hs.2.trans_lt ht.2⟩).const_mul A)
    (continuousOn_const.mul (HasDerivAt.continuousOn fun s hs =>
      leftFirst_hasDerivAt ⟨hs.1, hs.2.trans_lt ht.2⟩))
    (by
      intro s hs
      have hd := (left_flux_hasDerivAt ⟨hs.1, hs.2.trans ht.2⟩).const_mul A
      convert hd using 1
      · funext x
        ring
      · ring)
    (by
      intro s hs
      dsimp [kernel, A]
      rw [min_eq_left hs.2, max_eq_right hs.2]
      ring)
  have hr := energy_on_branch (a := t) (b := π) (ψ := fun s => kernel s t)
    (f := fun x => B * rightMode x) (d := fun x => B * rightFirst x) ht.2.le
    (fun s hs => (rightMode_hasDerivAt ⟨ht.1.trans_le hs.1, hs.2⟩).const_mul B)
    (continuousOn_const.mul (HasDerivAt.continuousOn fun s hs =>
      rightFirst_hasDerivAt ⟨ht.1.trans_le hs.1, hs.2⟩))
    (by
      intro s hs
      have hd := (right_flux_hasDerivAt ⟨ht.1.trans hs.1, hs.2⟩).const_mul B
      convert hd using 1
      · funext x
        ring
      · ring)
    (by
      intro s hs
      simp [kernel, B, min_eq_right hs.1, max_eq_left hs.1])
  refine ⟨hl.1.trans hr.1, ?_⟩
  rw [energy, ← intervalIntegral.integral_add_adjacent_intervals hl.1 hr.1, hl.2, hr.2]
  simp only [sin_zero, sin_pi, zero_mul, sub_zero]
  have hW := (kernel_derivative_jump ht).2.2
  rw [kernel_diagonal]
  dsimp [A, B]
  linear_combination ((π/2)*leftMode t * rightMode t) * hW

end
end PersymmetricExtremals.Chains.SineContinuum.LegendreForm
