import PersymmetricExtremals.Chains.Sobolev.CausalL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The distributional/AE derivative is established for arbitrary L2 data, using the Lebesgue
differentiation theorem.
Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.Sobolev
noncomputable section
open PersymmetricExtremals.Chains.Continuum Set MeasureTheory Real
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- The identity `rawFeature x t = sqrt 2*causalKernel x t`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem rawFeature_causal (x t : ℝ) : rawFeature x t = sqrt 2*causalKernel x t := by by_cases h : t ≤ x <;> simp [rawFeature, causalKernel, h]

/-- Integrability: `Integrable (fun t => causalKernel x t*g t)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalKernel_product_integrable (g : FeatureSpace) (x : ℝ) :
    Integrable (fun t => causalKernel x t*g t) := by
  have h := (L2.integrable_inner (𝕜 := ℝ) (feature x) g).const_mul (sqrt 2)⁻¹
  apply h.congr
  filter_upwards [feature_coe x] with t ht
  rw [ht]
  change (sqrt 2)⁻¹*(g t*rawFeature x t) = causalKernel x t*g t
  rw [rawFeature_causal]
  field_simp

/-- Integrability on a set: `IntegrableOn (fun t => exp t*g t) (Iic x)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalHead_integrable (g : FeatureSpace) (x : ℝ) :
    IntegrableOn (fun t => exp t*g t) (Iic x) := by
  apply (integrable_indicator_iff measurableSet_Iic).mp
  have he : (Iic x).indicator (fun t => exp t*g t) =
      (fun t => exp x*(causalKernel x t*g t)) := by
    funext t
    by_cases h : t ≤ x
    · rw [indicator_of_mem (show t ∈ Iic x from h), causalKernel,
        indicator_of_mem (show t ∈ Iic x from h), exp_sub]
      field_simp
    · simp [causalKernel, h]
  rw [he]
  exact (causalKernel_product_integrable g x).const_mul (exp x)

/-- The identity `causalValue g x = exp (-x)*∫ t in Iic x, exp t*g t`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalValue_head (g : FeatureSpace) (x : ℝ) :
    causalValue g x = exp (-x)*∫ t in Iic x, exp t*g t := by
  rw [causalValue_integral]
  have he (t : ℝ) : causalKernel x t*g t =
      exp (-x)*(Iic x).indicator (fun t => exp t*g t) t := by
    by_cases h : t ≤ x <;>
      simp [causalKernel, h, exp_sub, exp_neg, div_eq_mul_inv, mul_comm, mul_assoc]
  simp_rw [he]
  rw [integral_const_mul, integral_indicator measurableSet_Iic]

/-- The identity `exp x*causalValue g x = ∫ t in Iic x, exp t*g t`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalValue_head_mul (g : FeatureSpace) (x : ℝ) :
    exp x*causalValue g x = ∫ t in Iic x, exp t*g t := by rw [causalValue_head, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- The integrating-factor formula holds at every point, for any anchor.

The identity `causalValue g x = exp (-x)*(exp a*causalValue g a+∫ t in a..x, exp t*g t)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalValue_primitive (g : FeatureSpace) (a x : ℝ) :
    causalValue g x = exp (-x)*(exp a*causalValue g a+∫ t in a..x, exp t*g t) := by
  have h := intervalIntegral.integral_Iic_sub_Iic (causalHead_integrable g a) (causalHead_integrable g x)
  rw [← causalValue_head_mul g x, ← causalValue_head_mul g a] at h
  have he : exp a*causalValue g a+(∫ t in a..x, exp t*g t) = exp x*causalValue g x := by linarith
  rw [he, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

/-- The bound `LocallyIntegrable (fun t => exp t*g t) volume`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalHead_locallyIntegrable (g : FeatureSpace) :
    LocallyIntegrable (fun t => exp t*g t) volume :=
  ((Lp.memLp g).locallyIntegrable (by norm_num)).continuous_mul continuous_exp

/-- Absolute continuity on an interval: `AbsolutelyContinuousOnInterval (causalValue g)
a b`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalValue_absolutelyContinuous (g : FeatureSpace) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (causalValue g) a b := by
  have hg : IntervalIntegrable (fun t => exp t*g t) volume a b := by
    apply intervalIntegrable_iff.mpr
    exact ((causalHead_locallyIntegrable g).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have hp := hg.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc : a ∈ uIcc a b)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => exp a*causalValue g a) a b :=
    (contDiff_const.contDiffOn : ContDiffOn ℝ 1 (fun _ : ℝ => exp a*causalValue g a) (uIcc a b)).absolutelyContinuousOnInterval
  have he : AbsolutelyContinuousOnInterval (fun x : ℝ => exp (-x)) a b :=
    ((contDiff_exp.comp contDiff_neg).contDiffOn : ContDiffOn ℝ 1 (fun x : ℝ => exp (-x)) (uIcc a b)).absolutelyContinuousOnInterval
  apply (he.mul (hc.add hp)).congr
  intro x _
  exact (causalValue_primitive g a x).symm

/-- The distributional/AE derivative is established for arbitrary L2 data, using the Lebesgue
differentiation theorem.

The eventual or almost-everywhere property `∀ᵐ x, HasDerivAt (causalValue
g) (g x-causalValue g x) x`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalValue_hasDerivAt_ae (g : FeatureSpace) :
    ∀ᵐ x, HasDerivAt (causalValue g) (g x-causalValue g x) x := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (causalHead_locallyIntegrable g)] with x hx
  have hp := (hasDerivAt_const x (exp (0:ℝ)*causalValue g 0)).add (hx 0)
  have he := (hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  have hd := he.mul hp
  change HasDerivAt (fun x => exp (-x)*(exp (0:ℝ)*causalValue g 0+
      ∫ t in (0:ℝ)..x, exp t*g t))
    (exp (-x)*(-1)*(exp (0:ℝ)*causalValue g 0+∫ t in (0:ℝ)..x, exp t*g t)+
      exp (-x)*(0+exp x*g x)) x at hd
  have hfun : (fun x => exp (-x)*(exp (0:ℝ)*causalValue g 0+
      ∫ t in (0:ℝ)..x, exp t*g t)) = causalValue g :=
    funext (fun x => (causalValue_primitive g 0 x).symm)
  rw [hfun] at hd
  convert hd using 1
  rw [causalValue_primitive g 0 x]
  have hexp : exp (-x)*exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  linear_combination -(g x)*hexp

end
end PersymmetricExtremals.Chains.Sobolev
