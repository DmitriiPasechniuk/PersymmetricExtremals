import PersymmetricExtremals.Chains.StringMeasure.StringTails
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

namespace PersymmetricExtremals.Chains.StringMeasure

open Set Filter MeasureTheory GroundState
open scoped Topology

noncomputable section

/-- Local absolute continuity is preserved by an increasing differentiable
change of coordinates. Apply the fundamental theorem on each image interval. -/
theorem locallyAC_comp_orderIso {f : ℝ → ℝ} {e : ℝ ≃o ℝ} {J : ℝ → ℝ}
    (he : ∀ x, HasDerivAt (e : ℝ → ℝ) (J x) x)
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (f ∘ e) a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  let G (x : ℝ) := |J x| • deriv f (e x)
  have hJ (s : Set ℝ) (x : ℝ) (_hx : x ∈ s) : HasDerivWithinAt (e : ℝ → ℝ) (J x) s x :=
    (he x).hasDerivWithinAt
  have hI : IntervalIntegrable G volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
      (hJ _) e.injective.injOn (deriv f)).1
    rw [e.image_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le (e.monotone hab)]
    exact (hf (e a) (e b)).intervalIntegrable_deriv
  have hP := hI.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hC : AbsolutelyContinuousOnInterval (fun _ : ℝ => f (e a)) a b :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => f (e a))).contDiffOn.absolutelyContinuousOnInterval
  refine (hC.fun_add hP).congr ?_
  intro x hx
  rw [uIcc_of_le hab] at hx
  have hax : a ≤ x := hx.1
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioc a x) measurableSet_Ioc
    (hJ _) e.injective.injOn (deriv f)
  rw [e.image_Ioc, ← intervalIntegral.integral_of_le (e.monotone hax),
    ← intervalIntegral.integral_of_le hax,
    (hf (e a) (e x)).integral_deriv_eq_sub] at h
  change f (e a) + (∫ t in a..x, G t) = f (e x)
  rw [← h]
  ring

private theorem locallyAC_of_derivative {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    (hdc : Continuous d) (a b : ℝ) :
    AbsolutelyContinuousOnInterval f a b := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  apply ContDiff.contDiffOn
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x => (hd x).differentiableAt, (funext fun x => (hd x).deriv) ▸ hdc⟩

/-- Bounded solutions of the free string equation. The first
derivative is locally absolutely continuous, so the equation holds weakly
as well as almost everywhere. -/
structure FreeStringMode (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x)
    (hc : HasCompactSupport m.value) (τ : ℝ) (f : ℝ → ℝ) : Prop where
  differentiable : Differentiable ℝ f
  locallyAC : ∀ a b, AbsolutelyContinuousOnInterval (deriv f) a b
  equation : ∀ᵐ x : ℝ, HasDerivAt (deriv f) (-τ * stringDensity m hm hc x * f x) x
  bounded : Bornology.IsBounded (range f)

theorem kernelEigen_freeStringMode (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x)
    (hc : HasCompactSupport m.value) {a : ℝ} (ha : a ≠ 0) {g : m.space}
    (hg : m.kernel g = a • g) :
    FreeStringMode m hm hc (stringLevel m hm a) (stringEigenRep m hm hc g) := by
  let u := kernelEigenRep m g
  let u₀ := uMinus m hm
  let B := proportionality m hm
  let e := coordinateIso m hm hc
  let U := groundProduct m hm
  have hB : 0 < B := (normalized_ground_solutions m hm hc).2.2.2.1
  have h0 (x : ℝ) : 0 < u₀ x := ((normalized_ground_solutions m hm hc).2.2.1 x).1
  have hU (x : ℝ) : U x = u₀ x^2/B :=
    (eq_div_iff hB.ne').2 (by rw [mul_comm]; exact (uMinus_sq_eq m hm hc x).symm)
  obtain ⟨d, hd, hda, _⟩ := (kernelEigen_derivative m ha hg).2
  obtain ⟨d₀, hd₀, hd₀a, _⟩ := (normalized_ground_solutions m hm hc).1.derivative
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
  have hW : ∀ x y, AbsolutelyContinuousOnInterval W x y := by
    intro x y
    have huAC := locallyAC_of_derivative hd (locallyAC_continuous hda) x y
    have hu₀AC := locallyAC_of_derivative hd₀ (locallyAC_continuous hd₀a) x y
    simpa only [W, div_eq_mul_inv, mul_comm _ B⁻¹, Pi.sub_apply] using
      (((hda x y).fun_mul hu₀AC).sub (huAC.fun_mul (hd₀a x y))).const_mul B⁻¹
  have hderiv : deriv (stringEigenRep m hm hc g) = W ∘ e.symm :=
    funext fun y => (hdrep y).deriv
  refine ⟨fun y => (hdrep y).differentiableAt, ?_, stringEigen_derivative m hm hc ha hg, ?_⟩
  · rw [hderiv]
    exact locallyAC_comp_orderIso (coordinateInverse_hasDerivAt m hm hc) hW
  · obtain ⟨-, -, -, -, -, -, -, h⟩ := stringEigenRep_free_ends m hm hc g
    exact h

theorem coordinate_quasiMeasurePreserving (m : Continuum.PackingDensity)
    (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value) :
    Measure.QuasiMeasurePreserving (coordinate m hm) volume volume := by
  let e := coordinateIso m hm hc
  refine ⟨(coordinate_continuous m hm hc).measurable, Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_⟩
  have hpre : e ⁻¹' s = e.symm '' s := by
    ext y
    refine ⟨fun h => ⟨e y,h,e.symm_apply_apply y⟩,?_⟩
    rintro ⟨x,hx,rfl⟩
    simpa only [mem_preimage,e.apply_symm_apply] using hx
  change Measure.map e volume s = 0
  rw [Measure.map_apply e.continuous.measurable hs,hpre]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun y _ => (coordinateInverse_hasDerivAt m hm hc y).hasDerivWithinAt)
    e.symm.injective.injOn (fun _ => 1)
  rw [Measure.restrict_eq_zero.mpr hzero,lintegral_zero_measure,
    lintegral_const,Measure.restrict_apply_univ,one_mul] at h
  exact h

/-- Pulling a bounded free-string solution back along the ground-state
coordinate restores the Schrödinger equation with its shifted mass. -/
theorem freeString_pullback (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x)
    (hc : HasCompactSupport m.value) {τ : ℝ} {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) :
    let u : ℝ → ℝ := fun x => uMinus m hm x * f (coordinate m hm x)
    ∃ d : ℝ → ℝ, (∀ x, HasDerivAt u (d x) x) ∧
      (∀ a b, AbsolutelyContinuousOnInterval d a b) ∧
      (∀ᵐ x, HasDerivAt d ((1-(coupling m+τ/varpi m hm)*m.value x)*u x) x) := by
  let e := coordinateIso m hm hc
  let u₀ := uMinus m hm
  let U := groundProduct m hm
  let B := proportionality m hm
  let u (x : ℝ) := u₀ x * f (e x)
  have hB : 0 < B := (normalized_ground_solutions m hm hc).2.2.2.1
  have h0 (x : ℝ) : 0 < u₀ x := ((normalized_ground_solutions m hm hc).2.2.1 x).1
  have hUsq (x : ℝ) : u₀ x^2 = B*U x := uMinus_sq_eq m hm hc x
  have hU (x : ℝ) : (U x)⁻¹ = B/u₀ x^2 := by
    rw [eq_div_iff (pow_ne_zero _ (h0 x).ne'),hUsq,← mul_assoc,
      mul_comm (U x)⁻¹ B, mul_assoc, inv_mul_cancel₀ (groundProduct_pos m hm hc x).ne',mul_one]
  obtain ⟨d₀, hd₀, hd₀a, hd₀e⟩ := (normalized_ground_solutions m hm hc).1.derivative
  have hdf (x : ℝ) := (hf.differentiable x).hasDerivAt
  have he (x : ℝ) : HasDerivAt (e : ℝ → ℝ) ((U x)⁻¹) x :=
    coordinate_hasDerivAt m hm hc x
  let v : ℝ → ℝ := f ∘ e
  let q : ℝ → ℝ := deriv f ∘ e
  let r (x : ℝ) := B/u₀ x
  let d (x : ℝ) := d₀ x * v x + r x * q x
  have hv (x : ℝ) : HasDerivAt v (q x*(U x)⁻¹) x := (hdf (e x)).comp x (he x)
  have hr (x : ℝ) : HasDerivAt r (-(B*d₀ x)/u₀ x^2) x := by
    exact ((hasDerivAt_const x B).div (hd₀ x) (h0 x).ne').congr_deriv (by ring)
  have hud (x : ℝ) : HasDerivAt u (d x) x := by
    apply ((hd₀ x).mul (hv x)).congr_deriv
    dsimp [d,r]
    rw [hU]
    field_simp [(h0 x).ne']
    ring
  have hq (a b : ℝ) : AbsolutelyContinuousOnInterval q a b := locallyAC_comp_orderIso he hf.locallyAC a b
  have hqC : Continuous q := locallyAC_continuous hq
  have hUC : Continuous fun x => (U x)⁻¹ :=
    (groundProduct_continuous m hm hc).inv₀ (fun x => (groundProduct_pos m hm hc x).ne')
  have hrC : Continuous fun x => -(B*d₀ x)/u₀ x^2 :=
    (continuous_const.mul (locallyAC_continuous hd₀a)).neg.div
      ((equation_continuous m (normalized_ground_solutions m hm hc).1).pow _)
      (fun x => pow_ne_zero _ (h0 x).ne')
  refine ⟨d,hud,?_,?_⟩
  · intro a b
    have hva := locallyAC_of_derivative hv (hqC.mul hUC) a b
    have hra := locallyAC_of_derivative hr hrC a b
    exact ((hd₀a a b).fun_mul hva).fun_add (hra.fun_mul (hq a b))
  · filter_upwards [hd₀e,(coordinate_quasiMeasurePreserving m hm hc).ae hf.equation] with x hx hfe
    have hqe : HasDerivAt q ((-τ*stringDensity m hm hc (e x)*f (e x))*(U x)⁻¹) x :=
      hfe.comp x (he x)
    apply ((hx.mul (hv x)).add ((hr x).mul hqe)).congr_deriv
    have hρ : stringDensity m hm hc (e x) = m.value x*(U x)^2/varpi m hm :=
      stringDensity_at_coordinate m hm hc x
    have hU' : U x = u₀ x^2/B :=
      (eq_div_iff hB.ne').2 (by rw [mul_comm]; exact (hUsq x).symm)
    dsimp only [u,r,v,Function.comp_apply]
    rw [hρ,hU x,hU']
    field_simp [(h0 x).ne', hB.ne', (varpi_pos m hm hc).ne']
    rw [show coordinate m hm x = e x from rfl]
    dsimp only [u₀]
    ring

end
end PersymmetricExtremals.Chains.StringMeasure
