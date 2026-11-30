import PersymmetricExtremals.Chains.StringMeasure.EigenfunctionODE
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

namespace PersymmetricExtremals.Chains.StringMeasure

open GroundState MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

variable (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem coordinateInverse_hasDerivAt (y : ℝ) :
    HasDerivAt ((coordinateIso m hm hc).symm : ℝ → ℝ)
      (groundProduct m hm ((coordinateIso m hm hc).symm y)) y := by
  let e := coordinateIso m hm hc
  have hx := coordinate_hasDerivAt m hm hc (e.symm y)
  have hp := groundProduct_pos m hm hc (e.symm y)
  have h := HasDerivAt.of_local_left_inverse (f := coordinate m hm)
    (e.symm.continuous.continuousAt (x := y)) hx (inv_ne_zero hp.ne')
    (Eventually.of_forall fun y' => e.apply_symm_apply y')
  simpa only [inv_inv] using h

theorem coordinateInverse_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving ((coordinateIso m hm hc).symm : ℝ → ℝ) volume volume := by
  let e := coordinateIso m hm hc
  refine ⟨e.symm.continuous.measurable, Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_⟩
  have hs' : e.symm ⁻¹' s = e '' s := by
    ext y
    refine ⟨fun h => ⟨e.symm y, h, e.apply_symm_apply y⟩, ?_⟩
    rintro ⟨x,hx,rfl⟩
    simpa only [mem_preimage, e.symm_apply_apply] using hx
  rw [Measure.map_apply e.symm.continuous.measurable hs, hs']
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun x _ => (coordinate_hasDerivAt m hm hc x).hasDerivWithinAt)
    e.injective.injOn (fun _ => 1)
  rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure,
    lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  exact h

/-- The level in the normalized string associated to a nonzero kernel eigenvalue. -/
def stringLevel (a : ℝ) : ℝ := varpi m hm * (2/a - coupling m)

/-- The regular representative is divided by the positive ground state in the string coordinate. -/
def stringEigenRep (g : m.space) (y : ℝ) : ℝ :=
  let x := (coordinateIso m hm hc).symm y
  kernelEigenRep m g x / uMinus m hm x


/-- A nonzero eigenvalue of the kernel gives the string differential
equation in the normalized coordinate. -/
theorem stringEigen_derivative {a : ℝ} (ha : a ≠ 0) {g : m.space}
    (hg : m.kernel g = a • g) :
    ∀ᵐ y : ℝ, HasDerivAt (deriv (stringEigenRep m hm hc g))
      (-(stringLevel m hm a) * stringDensity m hm hc y * stringEigenRep m hm hc g y) y := by
  let u := kernelEigenRep m g
  let u₀ := uMinus m hm
  let B := proportionality m hm
  let e := coordinateIso m hm hc
  let U := groundProduct m hm
  have hB : 0 < B := (normalized_ground_solutions m hm hc).2.2.2.1
  have h0 (x : ℝ) : 0 < u₀ x := ((normalized_ground_solutions m hm hc).2.2.1 x).1
  have hU (x : ℝ) : U x = u₀ x^2/B :=
    (eq_div_iff hB.ne').2 (by rw [mul_comm]; exact (uMinus_sq_eq m hm hc x).symm)
  obtain ⟨d, hd, _, hda⟩ := (kernelEigen_derivative m ha hg).2
  obtain ⟨d₀, hd₀, _, hd₀a⟩ := (normalized_ground_solutions m hm hc).1.derivative
  let W (x : ℝ) := (d x*u₀ x - u x*d₀ x)/B
  have hdrep (y : ℝ) : HasDerivAt (stringEigenRep m hm hc g) (W (e.symm y)) y := by
    let x := e.symm y
    have h := ((hd x).div (hd₀ x) (h0 x).ne').comp y (coordinateInverse_hasDerivAt m hm hc y)
    have he : HasDerivAt (stringEigenRep m hm hc g)
        (((d x*u₀ x - u x*d₀ x)/u₀ x^2)*U x) y := h
    apply he.congr_deriv
    rw [hU]
    unfold W
    field_simp [(h0 x).ne']
    rfl
  have hderiv : deriv (stringEigenRep m hm hc g) = fun y => W (e.symm y) :=
    funext fun y => (hdrep y).deriv
  rw [hderiv]
  filter_upwards [(coordinateInverse_quasiMeasurePreserving m hm hc).ae hda,
    (coordinateInverse_quasiMeasurePreserving m hm hc).ae hd₀a] with y hy hy₀
  let x := e.symm y
  have hW : HasDerivAt W ((coupling m - 2/a)*m.value x*u x*u₀ x/B) x := by
    have h : HasDerivAt W
        ((((1-(2/a)*m.value x)*u x)*u₀ x + d x*d₀ x -
          (d x*d₀ x + u x*((1-coupling m*m.value x)*u₀ x)))/B) x :=
      ((hy.mul (hd₀ x)).sub ((hd x).mul hy₀)).div_const B
    apply h.congr_deriv
    ring
  apply (hW.comp y (coordinateInverse_hasDerivAt m hm hc y)).congr_deriv
  have hρ : stringDensity m hm hc y = m.value x*(U x)^2/varpi m hm :=
    (congrArg (stringDensity m hm hc) (e.apply_symm_apply y).symm).trans
      (stringDensity_at_coordinate m hm hc x)
  rw [hρ]
  change ((coupling m - 2/a)*m.value x*u x*u₀ x/B) * U x =
    -(varpi m hm * (2/a - coupling m)) * (m.value x * (U x)^2 / varpi m hm) * (u x/u₀ x)
  rw [hU]
  field_simp [ha, hB.ne', (h0 x).ne', (varpi_pos m hm hc).ne']
  ring

end
end PersymmetricExtremals.Chains.StringMeasure
