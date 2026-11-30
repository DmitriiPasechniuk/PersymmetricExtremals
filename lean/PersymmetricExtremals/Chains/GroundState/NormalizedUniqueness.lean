import PersymmetricExtremals.Chains.GroundState.NormalizedSolutions

namespace PersymmetricExtremals.Chains.GroundState

open MeasureTheory Real Set Filter
open scoped Topology Interval

private theorem continuousDerivative_contDiff {u d : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt u (d x) x) (hc : Continuous d) : ContDiff ℝ 1 u := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  rw [show deriv u = d by funext x; exact (hd x).deriv]
  exact hc

private theorem locallyAC_const_of_deriv_zero {u : ℝ → ℝ}
    (hac : ∀ a b, AbsolutelyContinuousOnInterval u a b)
    (h : ∀ᵐ x, HasDerivAt u 0 x) (a b : ℝ) : u a = u b := by
  have hz := Sobolev.locallyAC_integral_eq_sub hac h a b
  simpa [sub_eq_zero, eq_comm] using hz

/-- Agreement on a neighborhood with a positive ground solution forces equality everywhere. -/
theorem solutions_eq_of_eventuallyEq {m : Continuum.PackingDensity} {u v : ℝ → ℝ} {x₀ : ℝ}
    (hu : SolvesGroundEquation m u) (hv : SolvesGroundEquation m v)
    (hpos : ∀ x, 0 < u x) (he : v =ᶠ[𝓝 x₀] u) : v = u := by
  obtain ⟨p, hp, hap, hep⟩ := hu.derivative
  obtain ⟨q, hq, haq, heq⟩ := hv.derivative
  let W := fun x => q x * u x - v x * p x
  have huac : ∀ a b, AbsolutelyContinuousOnInterval u a b := fun a b =>
    (continuousDerivative_contDiff hp (locallyAC_continuous hap)).contDiffOn.absolutelyContinuousOnInterval
  have hvac : ∀ a b, AbsolutelyContinuousOnInterval v a b := fun a b =>
    (continuousDerivative_contDiff hq (locallyAC_continuous haq)).contDiffOn.absolutelyContinuousOnInterval
  have hwac (a b : ℝ) : AbsolutelyContinuousOnInterval W a b :=
    ((haq a b).mul (huac a b)).sub ((hvac a b).mul (hap a b))
  have hder : ∀ᵐ x, HasDerivAt W 0 x := by
    filter_upwards [hep,heq] with x hup hvq
    have h := (hvq.mul (hp x)).sub ((hq x).mul hup)
    convert h using 1
    ring
  have h0p : q x₀ = p x₀ := (hq x₀).unique ((hp x₀).congr_of_eventuallyEq he)
  have h0w : W x₀ = 0 := by
    simp only [W, h0p, he.eq_of_nhds, mul_comm, sub_self]
  have hW (x : ℝ) : W x = 0 :=
    (locallyAC_const_of_deriv_zero hwac hder x x₀).trans h0w
  let r x := v x / u x
  have hd (x : ℝ) : HasDerivAt r 0 x := by
    have h := (hq x).div (hp x) (hpos x).ne'
    change HasDerivAt r (W x / u x ^ 2) x at h
    rwa [hW x, zero_div] at h
  have hrac (a b : ℝ) : AbsolutelyContinuousOnInterval r a b :=
    (continuousDerivative_contDiff hd continuous_const).contDiffOn.absolutelyContinuousOnInterval
  funext x
  have hr := locallyAC_const_of_deriv_zero hrac (Eventually.of_forall hd) x x₀
  change v x / u x = v x₀ / u x₀ at hr
  rw [he.eq_of_nhds, div_self (hpos x₀).ne'] at hr
  exact (div_eq_iff (hpos x).ne').mp hr |>.trans (one_mul _)

theorem uMinus_unique (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x)
    (hc : HasCompactSupport m.value) {v : ℝ → ℝ} (hv : SolvesGroundEquation m v)
    (h : ∀ x, (∀ z < x, m.value z = 0) → v x = exp x) :
    v = uMinus m hm := by
  obtain ⟨a,_,_,ha,_⟩ := compact_support_bounds m hc
  obtain ⟨hl,_,hp,_,_,hL,_⟩ := normalized_ground_solutions m hm hc
  apply solutions_eq_of_eventuallyEq (x₀ := a-1) hl hv (fun x => (hp x).1)
  filter_upwards [Iio_mem_nhds (by linarith : a-1 < a)] with x hx
  have hh : ∀ z < x, m.value z = 0 := fun z hz => ha z (hz.trans hx)
  rw [h x hh, hL x hh]

theorem uPlus_unique (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x)
    (hc : HasCompactSupport m.value) {v : ℝ → ℝ} (hv : SolvesGroundEquation m v)
    (h : ∀ x, (∀ z > x, m.value z = 0) → v x = exp (-x)) :
    v = uPlus m hm := by
  obtain ⟨_,b,_,_,hb⟩ := compact_support_bounds m hc
  obtain ⟨_,hr,hp,_,_,_,hR⟩ := normalized_ground_solutions m hm hc
  apply solutions_eq_of_eventuallyEq (x₀ := b+1) hr hv (fun x => (hp x).2)
  filter_upwards [Ioi_mem_nhds (by linarith : b < b+1)] with x hx
  have hh : ∀ z > x, m.value z = 0 := fun z hz => hb z (hx.trans hz)
  rw [h x hh, hR x hh]

end PersymmetricExtremals.Chains.GroundState
