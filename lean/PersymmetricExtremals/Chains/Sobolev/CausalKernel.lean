import PersymmetricExtremals.Chains.Continuum.Transport
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A continuous candidate representative, in the same Hilbert space as the feature
family.
Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.Sobolev
noncomputable section
open PersymmetricExtremals.Chains.Continuum Set MeasureTheory Real
open scoped InnerProductSpace ENNReal

/-- The inverse kernel of d/dx+1 with the L2 boundary condition at -infinity.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
def causalKernel (x : ℝ) : ℝ → ℝ := (Iic x).indicator (fun t => exp (t-x))

/-- The bound `0 ≤ causalKernel x t`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalKernel_nonneg (x t : ℝ) : 0 ≤ causalKernel x t := by
  by_cases h : t ≤ x
  · rw [causalKernel, indicator_of_mem (show t ∈ Iic x from h)]
    exact (exp_pos _).le
  · simp [causalKernel, h]

/-- The bound `causalKernel x t ≤ 1`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalKernel_le_one (x t : ℝ) : causalKernel x t ≤ 1 := by
  by_cases h : t ≤ x
  · rw [causalKernel, indicator_of_mem (show t ∈ Iic x from h)]
    exact exp_le_one_iff.mpr (sub_nonpos.mpr h)
  · simp [causalKernel, h]

/-- Measurability: `Measurable (causalKernel x)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalKernel_measurable (x : ℝ) : Measurable (causalKernel x) :=
  (continuous_exp.comp (continuous_id.sub continuous_const)).measurable.indicator measurableSet_Iic

/-- Measurability: `Measurable (fun z : ℝ × ℝ => causalKernel z.1 z.2)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalKernel_joint_measurable : Measurable (fun z : ℝ × ℝ => causalKernel z.1 z.2) := by
  have he : (fun z : ℝ × ℝ => causalKernel z.1 z.2) =
      {z : ℝ × ℝ | z.2 ≤ z.1}.indicator (fun z => exp (z.2-z.1)) := by
    funext z
    by_cases h : z.2 ≤ z.1 <;> simp [causalKernel, h]
  rw [he]
  exact (by fun_prop : Measurable (fun z : ℝ × ℝ => exp (z.2-z.1))).indicator
    (measurableSet_le measurable_snd measurable_fst)

/-- The identity `causalKernel x t = exp (-x)*(Iic x).indicator (fun t => exp t) t`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalKernel_row_formula (x t : ℝ) :
    causalKernel x t = exp (-x)*(Iic x).indicator (fun t => exp t) t := by by_cases h : t ≤ x <;> simp [causalKernel, h, exp_sub, exp_neg, div_eq_mul_inv, mul_comm]

/-- Integrability: `Integrable (causalKernel x)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalKernel_row_integrable (x : ℝ) : Integrable (causalKernel x) := by
  change Integrable (fun t => causalKernel x t)
  simp_rw [causalKernel_row_formula]
  apply Integrable.const_mul
  have h := (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) x).integrable_indicator
    measurableSet_Iic
  simpa only [one_mul] using h

/-- The identity `(∫ t, causalKernel x t) = 1`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalKernel_row_mass (x : ℝ) : (∫ t, causalKernel x t) = 1 := by
  simp_rw [causalKernel_row_formula]
  rw [integral_const_mul, integral_indicator measurableSet_Iic]
  have h := integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) x
  simp only [one_mul, div_one] at h
  rw [h, exp_neg, inv_mul_cancel₀ (exp_ne_zero x)]

/-- The identity `causalKernel x t = exp t*(Ici t).indicator (fun x => exp (-x)) x`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalKernel_column_formula (t x : ℝ) :
    causalKernel x t = exp t*(Ici t).indicator (fun x => exp (-x)) x := by by_cases h : t ≤ x <;> simp [causalKernel, h, exp_sub, exp_neg, div_eq_mul_inv]

/-- Integrability: `Integrable (fun x => causalKernel x t)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalKernel_column_integrable (t : ℝ) : Integrable (fun x => causalKernel x t) := by
  simp_rw [causalKernel_column_formula]
  apply Integrable.const_mul
  apply IntegrableOn.integrable_indicator _ measurableSet_Ici
  apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
  simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) t

/-- The identity `(∫ x, causalKernel x t) = 1`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalKernel_column_mass (t : ℝ) : (∫ x, causalKernel x t) = 1 := by
  simp_rw [causalKernel_column_formula]
  rw [integral_const_mul, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have h := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) t
  simp only [neg_one_mul, div_neg, div_one, neg_neg] at h
  rw [h, exp_neg, mul_inv_cancel₀ (exp_ne_zero t)]

/-- A continuous candidate representative, in the same Hilbert space as the feature
family. Its Sobolev interpretation is proved separately.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
def causalValue (g : FeatureSpace) (x : ℝ) : ℝ := (sqrt 2)⁻¹ * inner ℝ (feature x) g

/-- Continuity: `Continuous (causalValue g)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalValue_continuous (g : FeatureSpace) : Continuous (causalValue g) :=
  (feature_continuous.inner continuous_const).const_mul _

/-- The identity `causalValue g x = ∫ t, causalKernel x t*g t`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalValue_integral (g : FeatureSpace) (x : ℝ) :
    causalValue g x = ∫ t, causalKernel x t*g t := by
  rw [causalValue, L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [feature_coe x] with t ht
  rw [ht]
  change (sqrt 2)⁻¹ * (g t*rawFeature x t) = causalKernel x t*g t
  by_cases h : t ≤ x
  · rw [rawFeature, causalKernel, indicator_of_mem (show t ∈ Iic x from h),
      indicator_of_mem (show t ∈ Iic x from h)]
    field_simp
  · simp [rawFeature, causalKernel, h]

/-- The measure with density given by the causal kernel at `x`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
def causalMeasure (x : ℝ) : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (causalKernel x t))

/-- The identity `causalMeasure x univ = 1`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalMeasure_univ (x : ℝ) : causalMeasure x univ = 1 := by
  rw [causalMeasure, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (causalKernel_row_integrable x)
    (Filter.Eventually.of_forall (causalKernel_nonneg x)), causalKernel_row_mass]
  norm_num

/-- The instance `IsProbabilityMeasure (causalMeasure x)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
instance (x : ℝ) : IsProbabilityMeasure (causalMeasure x) := ⟨causalMeasure_univ x⟩

/-- The bound `causalMeasure x ≤ volume`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalMeasure_le_volume (x : ℝ) : causalMeasure x ≤ volume := by
  rw [causalMeasure]
  calc
    _ ≤ volume.withDensity (fun _ => (1 : ℝ≥0∞)) := by
      apply withDensity_mono
      exact Filter.Eventually.of_forall (fun t => by
        simpa using ENNReal.ofReal_le_ofReal (causalKernel_le_one x t))
    _ = volume := withDensity_one

/-- The identity `(∫ t, f t ∂causalMeasure x) = ∫ t, causalKernel x t*f t`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalMeasure_integral (x : ℝ) (f : ℝ → ℝ) :
    (∫ t, f t ∂causalMeasure x) = ∫ t, causalKernel x t*f t := by
  rw [causalMeasure, integral_withDensity_eq_integral_toReal_smul
    (causalKernel_measurable x).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (causalKernel_nonneg _ _), smul_eq_mul]

/-- The bound `causalValue g x^2 ≤ ∫ t, causalKernel x t*g t^2`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalValue_sq_bound (g : FeatureSpace) (x : ℝ) :
    causalValue g x^2 ≤ ∫ t, causalKernel x t*g t^2 := by
  have hg : MemLp g 2 (causalMeasure x) := (Lp.memLp g).mono_measure (causalMeasure_le_volume x)
  have h := integral_sq_le_mass_mul (causalMeasure x) hg
  rw [causalMeasure_integral, ← causalValue_integral, Measure.real,
    causalMeasure_univ, ENNReal.toReal_one, one_mul, causalMeasure_integral] at h
  exact h

end
end PersymmetricExtremals.Chains.Sobolev
