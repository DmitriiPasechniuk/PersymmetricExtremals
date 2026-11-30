import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The inverse is division by the same multiplier; null endpoint zeros do not weaken the unitary
statement.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [MeasurableSpace α]

/-- A real measurable multiplier, nonzero almost everywhere. The weight need not be bounded or
bounded away from zero.
-/
structure L2Weight (μ : Measure α) where
  /-- Measurable weight multiplying representatives of L² classes. -/
  w : α → ℝ
  /-- Measurability needed to define the weighted measure and multiplication map. -/
  measurable : Measurable w
  /-- The weight is nonzero almost everywhere, allowing the reciprocal map to invert multiplication on equivalence classes. -/
  nonzero : ∀ᵐ x ∂μ, w x ≠ 0

namespace L2Weight
variable {μ : Measure α} (W : L2Weight μ)

/-- The density `w²` of the weighted measure. -/
def density (x : α) : ℝ≥0∞ := ENNReal.ofReal (W.w x^2)
/-- The weighted measure `w² μ`. -/
def measure : Measure α := μ.withDensity W.density

/-- Measurability: `Measurable W.density`. -/
theorem measurable_density : Measurable W.density := W.measurable.pow_const 2 |>.ennreal_ofReal

/-- The base measure is absolutely continuous with respect to the weighted measure. -/
theorem base_ac : μ ≪ W.measure := by
  apply withDensity_absolutelyContinuous' W.measurable_density.aemeasurable
  filter_upwards [W.nonzero] with x hx
  exact (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hx)).ne'

/-- The weighted measure is absolutely continuous with respect to the base measure. -/
theorem weight_ac : W.measure ≪ μ := withDensity_absolutelyContinuous _ _

/-- The bound `MemLp (fun x => W.w x*f x) 2 μ`. -/
theorem memLp_mul (f : Lp ℝ 2 W.measure) : MemLp (fun x => W.w x*f x) 2 μ := by
  have hm : AEStronglyMeasurable f μ := (Lp.aestronglyMeasurable f).mono_ac W.base_ac
  apply (memLp_two_iff_integrable_sq (W.measurable.aestronglyMeasurable.mul hm)).mpr
  have hi := (integrable_withDensity_iff_integrable_smul' W.measurable_density
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp (Lp.memLp f).integrable_sq
  simpa only [density,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,Pi.mul_apply,mul_pow] using hi

/-- Multiplication by the weight, from `L²(w² μ)` to `L²(μ)`. -/
def mul (f : Lp ℝ 2 W.measure) : Lp ℝ 2 μ := (W.memLp_mul f).toLp _

/-- The identity `W.mul f=ᵐ[μ] (fun x => W.w x*f x)`. -/
theorem mul_ae (f : Lp ℝ 2 W.measure) : W.mul f=ᵐ[μ] (fun x => W.w x*f x) :=
  (W.memLp_mul f).coeFn_toLp

/-- Multiplication by the square root of a density is an L² isometry. -/
def isometry : Lp ℝ 2 W.measure →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun := W.mul
  map_add' f g := by
    apply Lp.ext
    have hf := W.mul_ae f
    have hg := W.mul_ae g
    have hfg := W.mul_ae (f+g)
    have ha := W.base_ac.ae_eq (Lp.coeFn_add f g)
    filter_upwards [hf,hg,hfg,ha,Lp.coeFn_add (W.mul f) (W.mul g)] with x hf hg hfg ha hb
    rw [hfg,ha,hb]
    simp only [Pi.add_apply]
    rw [hf,hg,mul_add]
  map_smul' c f := by
    apply Lp.ext
    have hf := W.mul_ae f
    have hcf := W.mul_ae (c • f)
    have ha := W.base_ac.ae_eq (Lp.coeFn_smul c f)
    filter_upwards [hf,hcf,ha,Lp.coeFn_smul c (W.mul f)] with x hf hcf ha hb
    simp only [RingHom.id_apply] at hb ⊢
    rw [hcf,ha,hb]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [hf]
    ring
  norm_map' f := by
    change ‖W.mul f‖=‖f‖
    have hi : inner ℝ (W.mul f) (W.mul f)=inner ℝ f f := by
      rw [L2.inner_def,L2.inner_def]
      have hm := W.mul_ae f
      have he : (fun x => inner ℝ (W.mul f x) (W.mul f x))=ᵐ[μ]
          (fun x => W.w x^2*(f x)^2) := by
        filter_upwards [hm] with x hx
        rw [hx]
        change (W.w x*f x)*(W.w x*f x)=W.w x^2*(f x)^2
        ring
      rw [integral_congr_ae he]
      change _=(∫ x, inner ℝ (f x) (f x) ∂μ.withDensity W.density)
      rw [integral_withDensity_eq_integral_toReal_smul
        W.measurable_density (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      apply integral_congr_ae
      filter_upwards [] with x
      change W.w x^2*(f x)^2=(ENNReal.ofReal (W.w x^2)).toReal*(f x*f x)
      rw [ENNReal.toReal_ofReal (sq_nonneg _)]
      ring
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hi
    nlinarith [norm_nonneg (W.mul f),norm_nonneg f]

/-- The bound `MemLp (fun x => g x/W.w x) 2 W.measure`. -/
theorem memLp_div (g : Lp ℝ 2 μ) : MemLp (fun x => g x/W.w x) 2 W.measure := by
  have hm : AEStronglyMeasurable (fun x => g x/W.w x) W.measure :=
    by
      convert ((Lp.aestronglyMeasurable g).mul W.measurable.inv.aestronglyMeasurable).mono_ac W.weight_ac using 1
      funext x
      exact div_eq_mul_inv _ _
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply (integrable_withDensity_iff_integrable_smul' W.measurable_density
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  apply (Lp.memLp g).integrable_sq.congr
  filter_upwards [W.nonzero] with x hx
  simp only [density,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  field_simp

/-- The weighted isometry is surjective. -/
theorem isometry_surjective : Function.Surjective W.isometry := by
  intro g
  let f := (W.memLp_div g).toLp (fun x => g x/W.w x)
  refine ⟨f,?_⟩
  apply Lp.ext
  have hf := W.base_ac.ae_eq (W.memLp_div g).coeFn_toLp
  filter_upwards [W.mul_ae f,hf,W.nonzero] with x hm hf hx
  change W.mul f x=g x
  rw [hm,hf]
  field_simp

/-- The inverse is division by the same multiplier; null endpoint zeros do not weaken the unitary
statement.
-/
def equiv : Lp ℝ 2 W.measure ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  LinearIsometryEquiv.ofSurjective W.isometry W.isometry_surjective

end L2Weight
end
end PersymmetricExtremals.Chains.Continuum
