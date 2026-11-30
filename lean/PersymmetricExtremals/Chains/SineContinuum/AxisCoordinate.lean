import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace PersymmetricExtremals.Chains.SineContinuum

open Filter Set Real
open scoped Topology

noncomputable section

/-- The hypergeometric argument on the imaginary axis. -/
def axisLambda (u : ℝ) : ℝ := tanh (u / 2) ^ 2

private theorem half_sinh_pos {u : ℝ} (hu : 0 < u) : 0 < sinh (u/2) :=
  sinh_pos_iff.mpr (half_pos hu)

private theorem half_tanh_pos {u : ℝ} (hu : 0 < u) : 0 < tanh (u/2) := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (half_sinh_pos hu) (cosh_pos _)

theorem axisLambda_mem {u : ℝ} (hu : 0 < u) : axisLambda u ∈ Ioo (0 : ℝ) 1 :=
  ⟨sq_pos_of_pos (half_tanh_pos hu), tanh_sq_lt_one _⟩

private theorem axisLambda_complement (u : ℝ) :
    1 - axisLambda u = 1 / cosh (u/2)^2 := by
  unfold axisLambda
  rw [tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos (u/2)).ne']
  nlinarith only [cosh_sq_sub_sinh_sq (u/2)]

private theorem half_sinh_double (u : ℝ) : sinh u = 2 * sinh (u/2) * cosh (u/2) := by
  calc
    _ = sinh (2 * (u/2)) := by congr 1; ring
    _ = _ := sinh_two_mul _

/-- Hyperbolic coordinate identities used in Appendix B.1. -/
theorem axisLambda_hyperbolic {u : ℝ} (hu : 0 < u) :
    sqrt (axisLambda u) = tanh (u/2) ∧
    sinh u = 2 * sqrt (axisLambda u) / (1 - axisLambda u) ∧
    cosh u = (1 + axisLambda u) / (1 - axisLambda u) := by
  have Hsqrt : sqrt (axisLambda u) = tanh (u/2) := sqrt_sq (half_tanh_pos hu).le
  have Hcosh : cosh u = cosh (u/2)^2 + sinh (u/2)^2 := by
    calc
      _ = cosh (2 * (u/2)) := by congr 1; ring
      _ = _ := cosh_two_mul _
  refine ⟨Hsqrt, ?_, ?_⟩
  · rw [Hsqrt, axisLambda_complement, tanh_eq_sinh_div_cosh, half_sinh_double]
    field_simp [(cosh_pos (u/2)).ne']
  · rw [axisLambda_complement, axisLambda, tanh_eq_sinh_div_cosh, Hcosh]
    field_simp [(cosh_pos (u/2)).ne']

private theorem half_tanh_hasDerivAt (u : ℝ) :
    HasDerivAt (fun v : ℝ => tanh (v/2)) (1/(2*cosh (u/2)^2)) u := by
  have h := (((hasDerivAt_sinh (u/2)).div (hasDerivAt_cosh (u/2)) (cosh_pos (u/2)).ne').comp u
    ((hasDerivAt_id u).div_const 2))
  convert h using 1
  · funext v
    simp [tanh_eq_sinh_div_cosh]
  · field_simp [(cosh_pos (u/2)).ne']
    nlinarith only [cosh_sq_sub_sinh_sq (u/2)]

/-- The first derivative of the coordinate `λ`. -/
theorem axisLambda_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt axisLambda (2 * axisLambda u / sinh u) u := by
  have h : HasDerivAt axisLambda _ u := (half_tanh_hasDerivAt u).pow 2
  convert h using 1
  rw [axisLambda, half_sinh_double, tanh_eq_sinh_div_cosh]
  norm_num
  field_simp [(cosh_pos (u/2)).ne', (half_sinh_pos hu).ne']

/-- The second derivative of the coordinate `λ`. -/
theorem axisLambda_hasDerivAt_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv axisLambda) (2 * axisLambda u * (2 - cosh u) / sinh u ^ 2) u := by
  have h := ((axisLambda_hasDerivAt hu).const_mul 2).div (hasDerivAt_sinh u) (sinh_pos_iff.mpr hu).ne'
  have E : deriv axisLambda =ᶠ[𝓝 u] fun x => 2 * axisLambda x / sinh x :=
    (show ∀ᶠ x in 𝓝 u, 0 < x from Ioi_mem_nhds hu).mono
      (fun _ hx => (axisLambda_hasDerivAt hx).deriv)
  convert h.congr_of_eventuallyEq E using 1
  field_simp [(sinh_pos_iff.mpr hu).ne']

/-- The weight multiplying the hypergeometric solution in the substitution for `ψ`. -/
def axisAmplitude (u : ℝ) : ℝ := sqrt 2 * axisLambda u ^ (1/4 : ℝ)

theorem axisAmplitude_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt axisAmplitude (axisAmplitude u / (2 * sinh u)) u := by
  have hL := (axisLambda_mem hu).1
  have H := (((hasDerivAt_rpow_const (p := (1/4 : ℝ)) (Or.inl hL.ne')).comp u
    (axisLambda_hasDerivAt hu)).const_mul (sqrt 2))
  have H' : HasDerivAt axisAmplitude _ u := H
  convert H' using 1
  have hx :
      axisLambda u ^ ((1/4 : ℝ) - 1) * axisLambda u = axisLambda u ^ (1/4 : ℝ) := by
    calc
      _ = axisLambda u ^ ((1/4 : ℝ) - 1) * axisLambda u ^ (1 : ℝ) := by rw [rpow_one]
      _ = _ := by rw [← rpow_add hL]; norm_num
  unfold axisAmplitude
  calc
    _ = sqrt 2 * (axisLambda u ^ (1/4 : ℝ)) * (1/(2*sinh u)) := by ring
    _ = sqrt 2 * (axisLambda u ^ ((1/4 : ℝ) - 1) * axisLambda u) * (1/(2*sinh u)) := by rw [hx]
    _ = _ := by ring

theorem axisAmplitude_hasDerivAt_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv axisAmplitude) (axisAmplitude u * (1 - 2 * cosh u) / (4 * sinh u ^ 2)) u := by
  have h := (axisAmplitude_hasDerivAt hu).div ((hasDerivAt_sinh u).const_mul 2)
    (by have hs := sinh_pos_iff.mpr hu; positivity)
  have E : deriv axisAmplitude =ᶠ[𝓝 u] fun x => axisAmplitude x / (2 * sinh x) :=
    (show ∀ᶠ x in 𝓝 u, 0 < x from Ioi_mem_nhds hu).mono
      (fun _ hx => (axisAmplitude_hasDerivAt hx).deriv)
  convert h.congr_of_eventuallyEq E using 1
  field_simp [(sinh_pos_iff.mpr hu).ne']
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
