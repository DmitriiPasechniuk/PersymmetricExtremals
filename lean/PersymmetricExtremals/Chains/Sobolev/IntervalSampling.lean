import PersymmetricExtremals.Chains.Sobolev.PackingSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace PersymmetricExtremals.Chains.Sobolev

open MeasureTheory Set Real
open scoped Interval ENNReal
noncomputable section

theorem packingSlope_integrable_sq (u : H1) :
    Integrable (fun x => (packingSlope u x)^2) :=
  (packingRep_regular u).derivative_memLp.integrable_sq

theorem packingRep_sub_sq (u : H1) {a b : ℝ} (hab : a ≤ b) :
    (packingRep u b - packingRep u a)^2 ≤ (b-a) * ∫ x in a..b, (packingSlope u x)^2 := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  let d := packingSlope u
  let v := packingRep u b - packingRep u a
  let c := v/(b-a)
  have hd₀ : ∫ x in a..b, d x = v :=
    locallyAC_integral_eq_sub (packingRep_regular u).locally_ac (packingRep_regular u).derivative_ae a b
  let : IsFiniteMeasure (volume.restrict (Ioc a b) : Measure ℝ) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hd : IntervalIntegrable d volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab'.le).mpr
      (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        ((packingRep_regular u).derivative_memLp.restrict (Ioc a b)))
  have hs : IntervalIntegrable (fun t => (d t)^2) volume a b := (packingSlope_integrable_sq u).intervalIntegrable
  have hc : IntervalIntegrable (fun _ : ℝ => c^2) volume a b := intervalIntegrable_const
  have hnonneg : 0 ≤ ∫ x in a..b, (d x-c)^2 :=
    intervalIntegral.integral_nonneg hab'.le (fun _ _ => sq_nonneg _)
  have he : (fun x => (d x-c)^2) = fun x => (d x)^2 - (2*c)*d x + c^2 := by
    funext x
    ring
  rw [he, intervalIntegral.integral_add (hs.sub (hd.const_mul _)) hc,
    intervalIntegral.integral_sub hs (hd.const_mul _), intervalIntegral.integral_const_mul, hd₀,
    intervalIntegral.integral_const, smul_eq_mul] at hnonneg
  have hv : (b-a)*c = v := by
    dsimp [c]
    rw [mul_comm, div_mul_cancel₀ _ (sub_pos.mpr hab').ne']
  have heq : (b-a)*((∫ x in a..b, (d x)^2) - 2*c*v + (b-a)*c^2) =
      (b-a)*(∫ x in a..b, (d x)^2) - v^2 := by
    rw [← hv]
    ring
  have h := mul_nonneg (sub_nonneg.mpr hab'.le) hnonneg
  rw [heq] at h
  exact sub_nonneg.mp h

/-- The sharp second-moment estimate for averaging a point sample over an interval. -/
theorem packingRep_interval_difference (u : H1) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    (∫ x in a..b, (packingRep u x-packingRep u c)^2) ≤
      ((c-a)^2 * (∫ x in a..c, (packingSlope u x)^2) +
        (b-c)^2 * (∫ x in c..b, (packingSlope u x)^2))/2 := by
  let f := packingRep u
  let d := packingSlope u
  let L := ∫ x in a..c, (d x)^2
  let R := ∫ x in c..b, (d x)^2
  have hf : Continuous f := continuous_const.mul (H1.continuous_rep u)
  have hInt (x y : ℝ) : IntervalIntegrable (fun t => (f t-f c)^2) volume x y :=
    ((hf.sub continuous_const).pow 2).intervalIntegrable _ _
  have hmon {l x y r : ℝ} (hl : l ≤ x) (hm : x ≤ y) (hr : y ≤ r) :
      (∫ t in x..y, (d t)^2) ≤ ∫ t in l..r, (d t)^2 := by
    rw [intervalIntegral.integral_of_le hm, intervalIntegral.integral_of_le (hl.trans (hm.trans hr))]
    exact setIntegral_mono_set (packingSlope_integrable_sq u).integrableOn
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (Ioc_subset_Ioc hl hr))
  have hL : (∫ x in a..c, (f x-f c)^2) ≤ ∫ x in a..c, (c-x)*L := by
    apply intervalIntegral.integral_mono_on hac (hInt _ _)
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable a c)
    intro x hx
    calc
      _ = (f c-f x)^2 := by ring
      _ ≤ (c-x)*(∫ t in x..c, (d t)^2) := packingRep_sub_sq u hx.2
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmon hx.1 hx.2 le_rfl) (sub_nonneg.mpr hx.2)
  have hR : (∫ x in c..b, (f x-f c)^2) ≤ ∫ x in c..b, (x-c)*R := by
    apply intervalIntegral.integral_mono_on hcb (hInt _ _)
      (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable c b)
    intro x hx
    exact (packingRep_sub_sq u hx.1).trans
      (mul_le_mul_of_nonneg_left (hmon le_rfl hx.1 hx.2) (sub_nonneg.mpr hx.1))
  have hLc : (∫ x in a..c, (c-x)*L) = (c-a)^2*L/2 := by
    have hi : IntervalIntegrable (fun x : ℝ => x) volume a c := continuous_id.intervalIntegrable _ _
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  have hRc : (∫ x in c..b, (x-c)*R) = (b-c)^2*R/2 := by
    have hi : IntervalIntegrable (fun x : ℝ => x) volume c b := continuous_id.intervalIntegrable _ _
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub hi intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hLc] at hL
  rw [hRc] at hR
  rw [← intervalIntegral.integral_add_adjacent_intervals (hInt a c) (hInt c b)]
  linarith

theorem packingRep_pointwise_sq (u : H1) (c x : ℝ) :
    (packingRep u x-packingRep u c)^2 ≤
      |x-c| * |∫ t in c..x, (packingSlope u t)^2| := by
  rcases le_total c x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg
      (intervalIntegral.integral_nonneg h (fun _ _ => sq_nonneg _))]
    exact packingRep_sub_sq u h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h),
      intervalIntegral.integral_symm x c, abs_neg, abs_of_nonneg
      (intervalIntegral.integral_nonneg h (fun _ _ => sq_nonneg _))]
    calc
      _ = (packingRep u c-packingRep u x)^2 := by ring
      _ ≤ _ := packingRep_sub_sq u h

theorem packingRep_interval_moments (u : H1) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    ((c-a)^2 * (∫ t in a..c, (packingSlope u t)^2) +
      (b-c)^2 * (∫ t in c..b, (packingSlope u t)^2))/2 ≤
      (b-a)^2/2 * ∫ t in a..b, (packingSlope u t)^2 := by
  have hd (l r : ℝ) : IntervalIntegrable (fun t => (packingSlope u t)^2) volume l r :=
    (packingSlope_integrable_sq u).intervalIntegrable
  have ha : (0 : ℝ) ≤ ∫ t in a..c, (packingSlope u t)^2 :=
    intervalIntegral.integral_nonneg hac (fun _ _ => sq_nonneg _)
  have hb : (0 : ℝ) ≤ ∫ t in c..b, (packingSlope u t)^2 :=
    intervalIntegral.integral_nonneg hcb (fun _ _ => sq_nonneg _)
  have hL : (c-a)^2 ≤ (b-a)^2 := pow_le_pow_left₀ (sub_nonneg.mpr hac) (by linarith) _
  have hR : (b-c)^2 ≤ (b-a)^2 := pow_le_pow_left₀ (sub_nonneg.mpr hcb) (by linarith) _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hd a c) (hd c b)]
  linarith only [mul_le_mul_of_nonneg_right hL ha, mul_le_mul_of_nonneg_right hR hb]

theorem packingRep_interval_average (u : H1) {a c b : ℝ} (hab : a < b)
    (hac : a ≤ c) (hcb : c ≤ b) :
    let ℓ := b-a
    (1/ℓ)*(∫ t in a..b, (packingRep u t-packingRep u c)^2) ≤
      ((c-a)^2 * (∫ t in a..c, (packingSlope u t)^2) +
        (b-c)^2 * (∫ t in c..b, (packingSlope u t)^2))/(2*ℓ) ∧
    ((c-a)^2 * (∫ t in a..c, (packingSlope u t)^2) +
        (b-c)^2 * (∫ t in c..b, (packingSlope u t)^2))/(2*ℓ) ≤
      (ℓ/2) * (∫ t in a..b, (packingSlope u t)^2) := by
  intro ℓ
  have hℓ : 0 < ℓ := sub_pos.mpr hab
  have h₁ := mul_le_mul_of_nonneg_left (packingRep_interval_difference u hac hcb) (one_div_nonneg.mpr hℓ.le)
  have h₂ := mul_le_mul_of_nonneg_left (packingRep_interval_moments u hac hcb) (one_div_nonneg.mpr hℓ.le)
  let M := (c-a)^2 * (∫ t in a..c, (packingSlope u t)^2) +
    (b-c)^2 * (∫ t in c..b, (packingSlope u t)^2)
  have he : (1/ℓ)*(M/2) = M/(2*ℓ) := by field_simp [hℓ.ne']
  change (1/ℓ)*(∫ t in a..b, (packingRep u t-packingRep u c)^2) ≤ M/(2*ℓ) ∧
    M/(2*ℓ) ≤ (ℓ/2)*(∫ t in a..b, (packingSlope u t)^2)
  rw [← he]
  refine ⟨h₁,h₂.trans_eq ?_⟩
  change (1/ℓ) * ((ℓ^2/2)*(∫ t in a..b, (packingSlope u t)^2)) = _
  field_simp [hℓ.ne']

end
end PersymmetricExtremals.Chains.Sobolev
