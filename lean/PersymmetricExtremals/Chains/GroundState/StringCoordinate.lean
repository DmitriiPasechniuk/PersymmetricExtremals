import PersymmetricExtremals.Chains.GroundState.NormalizedSolutions
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace PersymmetricExtremals.Chains.GroundState

open MeasureTheory Real Set Filter
open scoped Interval Topology

noncomputable section

variable (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x)

/-- The product of the two normalized ground-state solutions. -/
def groundProduct (x : ℝ) : ℝ := uMinus m hm x * uPlus m hm x

/-- The increasing string coordinate, with the origin chosen at `x = 0`. -/
def coordinate (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (groundProduct m hm t)⁻¹

variable (hc : HasCompactSupport m.value)

include hc in
theorem groundProduct_pos (x : ℝ) : 0 < groundProduct m hm x := by
  obtain ⟨hl, hr⟩ := (normalized_ground_solutions m hm hc).2.2.1 x
  exact mul_pos hl hr

theorem equation_continuous {u : ℝ → ℝ} (h : SolvesGroundEquation m u) : Continuous u := by
  obtain ⟨d, hd, _, _⟩ := h.derivative
  exact continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)

include hc

theorem groundProduct_continuous : Continuous (groundProduct m hm) := by
  obtain ⟨hLeft,hRight,_⟩ := normalized_ground_solutions m hm hc
  exact (equation_continuous m hLeft).mul (equation_continuous m hRight)

theorem groundProduct_left {x : ℝ} (hx : ∀ z < x, m.value z = 0) :
    groundProduct m hm x = (proportionality m hm)⁻¹ * exp (2*x) := by
  obtain ⟨_,_,_,hp,he,hLeft,_⟩ := normalized_ground_solutions m hm hc
  have he' : uPlus m hm x = exp x / proportionality m hm := by
    apply (eq_div_iff hp.ne').mpr
    rw [mul_comm, ← he, hLeft x hx]
  unfold groundProduct
  rw [hLeft x hx, he', two_mul, exp_add, div_eq_mul_inv]
  ring

theorem groundProduct_right {x : ℝ} (hx : ∀ z > x, m.value z = 0) :
    groundProduct m hm x = proportionality m hm * exp (-2*x) := by
  obtain ⟨_,_,_,_,he,_,hRight⟩ := normalized_ground_solutions m hm hc
  unfold groundProduct
  rw [he, hRight x hx, show -2*x = -x + (-x) by ring, exp_add, mul_assoc]

theorem coordinate_hasDerivAt (x : ℝ) :
    HasDerivAt (coordinate m hm) (groundProduct m hm x)⁻¹ x := by
  have hcont := (groundProduct_continuous m hm hc).inv₀
    (fun y => (groundProduct_pos m hm hc y).ne')
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable _ _)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

theorem coordinate_strictMono : StrictMono (coordinate m hm) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(coordinate_hasDerivAt m hm hc x).deriv]
  exact inv_pos.mpr (groundProduct_pos m hm hc x)

theorem coordinate_continuous : Continuous (coordinate m hm) :=
  continuous_iff_continuousAt.mpr (fun x => (coordinate_hasDerivAt m hm hc x).continuousAt)

theorem coordinate_sub (a b : ℝ) :
    coordinate m hm b - coordinate m hm a =
      ∫ t in a..b, (groundProduct m hm t)⁻¹ := by
  have hcont : Continuous (fun x => (groundProduct m hm x)⁻¹) :=
    (groundProduct_continuous m hm hc).inv₀ (fun x => (groundProduct_pos m hm hc x).ne')
  unfold coordinate
  have ha : IntervalIntegrable (fun t => (groundProduct m hm t)⁻¹) volume 0 a :=
    hcont.intervalIntegrable _ _
  have hb : IntervalIntegrable (fun t => (groundProduct m hm t)⁻¹) volume a b :=
    hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]
  ring

private theorem coordinate_sub_lower {a b C : ℝ} (hab : a ≤ b)
    (hC : ∀ t ∈ Icc a b, groundProduct m hm t ≤ C) :
    (b - a) / C ≤ coordinate m hm b - coordinate m hm a := by
  have hcont : Continuous (fun x => (groundProduct m hm x)⁻¹) :=
    (groundProduct_continuous m hm hc).inv₀ (fun x => (groundProduct_pos m hm hc x).ne')
  rw [coordinate_sub m hm hc]
  have hB : IntervalIntegrable (fun t => (groundProduct m hm t)⁻¹) volume a b :=
    hcont.intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := C⁻¹))
    hB (fun t ht => inv_anti₀ (groundProduct_pos m hm hc t) (hC t ht))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using h

theorem coordinate_tendsto : Tendsto (coordinate m hm) atBot atBot ∧
    Tendsto (coordinate m hm) atTop atTop := by
  obtain ⟨A,B,-,hA,hB⟩ := compact_support_bounds m hc
  have hpos := (normalized_ground_solutions m hm hc).2.2.2.1
  let a := min A 0
  let b := max B 0
  let c := proportionality m hm
  have hcPos : 0 < c := hpos
  constructor
  · refine tendsto_atBot_atBot.mpr fun r => ?_
    refine ⟨min a (a - c⁻¹ * (coordinate m hm a - r)), ?_⟩
    intro x hx
    have hxa := hx.trans (min_le_left _ _)
    have hL : ∀ t ∈ Icc x a, groundProduct m hm t ≤ c⁻¹ := by
      intro t ht
      rw [groundProduct_left m hm hc (fun z hz => hA z
        (hz.trans_le (ht.2.trans (min_le_left _ _))))]
      have ht' := ht.2.trans (min_le_right _ _)
      have he : exp (2*t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hcPos.le)
    have hl := coordinate_sub_lower m hm hc hxa hL
    have hb : coordinate m hm a - r ≤ (a - x) / c⁻¹ := by
      apply (le_div_iff₀ (inv_pos.mpr hcPos)).mpr
      have hx' := hx.trans (min_le_right _ _)
      linarith only [hx']
    linarith
  · refine tendsto_atTop_atTop.mpr fun r => ?_
    refine ⟨max b (b + c * (r - coordinate m hm b)), ?_⟩
    intro x hx
    have hbx := (le_max_left _ _).trans hx
    have hR : ∀ t ∈ Icc b x, groundProduct m hm t ≤ c := by
      intro t ht
      rw [groundProduct_right m hm hc (fun z hz =>
        hB z ((le_max_left _ _).trans_lt (ht.1.trans_lt hz)))]
      have ht' := (le_max_right _ _).trans ht.1
      have he : exp (-2*t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he hcPos.le
    have hr := coordinate_sub_lower m hm hc hbx hR
    have hb : r - coordinate m hm b ≤ (x - b) / c := by
      apply (le_div_iff₀ hcPos).mpr
      have hx' := (le_max_right _ _).trans hx
      linarith only [hx']
    linarith

theorem coordinate_surjective : Function.Surjective (coordinate m hm) :=
  (coordinate_continuous m hm hc).surjective (coordinate_tendsto m hm hc).2
    (coordinate_tendsto m hm hc).1

/-- The inverse places the string density in its own coordinate. -/
def coordinateIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (coordinate m hm) (coordinate_strictMono m hm hc)
    (coordinate_surjective m hm hc)

end
end PersymmetricExtremals.Chains.GroundState
