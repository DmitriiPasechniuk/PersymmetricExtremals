import PersymmetricExtremals.Chains.Continuum.PackingDensity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace PersymmetricExtremals.Chains.Continuum.PackingDensity

open MeasureTheory Real Set Sobolev
open scoped InnerProductSpace Interval
noncomputable section

variable (m : PackingDensity)

theorem feature_eigenfunction {μ : ℝ} {u : FeatureSpace} (hu : m.featureGram u = μ • u) (x : ℝ) :
    μ * packingRep u x = ∫ y, exp (-|x-y|) * (m.value y * packingRep u y) := by
  have h := densityOperator_inner m.integrable (feature x) u
  change inner ℝ (feature x) (m.featureGram u) = _ at h
  rw [hu, real_inner_smul_right, packing_reproducing] at h
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
  dsimp only
  rw [feature_inner, packing_reproducing, abs_sub_comm y x]
  ring

theorem feature_eigenfunction_weak {μ : ℝ} {u : FeatureSpace}
    (hu : m.featureGram u = μ • u) (v : FeatureSpace) :
    (μ/2) * (∫ x, packingSlope v x * packingSlope u x + packingRep v x * packingRep u x) =
      ∫ x, m.value x * (packingRep v x * packingRep u x) := by
  have h := densityOperator_inner m.integrable v u
  change inner ℝ v (m.featureGram u) = _ at h
  rw [hu, real_inner_smul_right, packing_inner_energy] at h
  simp_rw [packing_reproducing] at h
  simpa only [mul_assoc, div_eq_mul_inv, one_mul] using h

private theorem packingRep_abs_le (u : FeatureSpace) (x : ℝ) : |packingRep u x| ≤ ‖u‖ := by
  rw [← packing_reproducing]
  simpa only [Real.norm_eq_abs, feature_norm, one_mul] using
    norm_inner_le_norm (𝕜 := ℝ) (feature x) u

private theorem source_integrable (u : FeatureSpace) : Integrable (fun y => m.value y * packingRep u y) := by
  apply (m.integrable.norm.mul_const ‖u‖).mono'
    (m.measurable.mul (continuous_const.mul (H1.continuous_rep u)).measurable).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun y => by
    change ‖m.value y * packingRep u y‖ ≤ ‖m.value y‖ * ‖u‖
    rw [norm_mul, Real.norm_eq_abs (packingRep u y)]
    exact mul_le_mul_of_nonneg_left (packingRep_abs_le u y) (norm_nonneg _))

private theorem right_moment_integrable {R : ℝ} (hR : ∀ y > R, m.value y = 0) (u : FeatureSpace) :
    Integrable (fun y => exp y * (m.value y * packingRep u y)) := by
  apply ((source_integrable m u).norm.const_mul (exp R)).mono'
    (continuous_exp.measurable.aestronglyMeasurable.mul (source_integrable m u).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y => by
    change ‖exp y * (m.value y * packingRep u y)‖ ≤ exp R * ‖m.value y * packingRep u y‖
    by_cases hy : y ≤ R
    · rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hy) (norm_nonneg _)
    · simp [hR y (lt_of_not_ge hy)]

theorem feature_eigenfunction_right {μ R : ℝ} {u : FeatureSpace}
    (hu : m.featureGram u = μ • u) (hR : ∀ y > R, m.value y = 0)
    (x : ℝ) (hx : R ≤ x) :
    μ * packingRep u x = exp (-x) * ∫ y, exp y * (m.value y * packingRep u y) := by
  rw [feature_eigenfunction m hu, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  dsimp only
  by_cases hy : y ≤ R
  · rw [abs_of_nonneg (sub_nonneg.mpr (hy.trans hx)), show -(x-y) = -x+y by ring, exp_add]
    ring
  · simp [hR y (lt_of_not_ge hy)]

private theorem feature_eigenfunction_backward {μ R : ℝ} {u : FeatureSpace}
    (hu : m.featureGram u = μ • u) (hR : ∀ y > R, m.value y = 0)
    (hzero : packingRep u R = 0) {x : ℝ} (_hx : x ≤ R) :
    μ * packingRep u x =
      ∫ y in Ioc x R, (exp (x-y) - exp (y-x)) * (m.value y * packingRep u y) := by
  let g y := m.value y * packingRep u y
  have hG : Integrable g := source_integrable m u
  have h := feature_eigenfunction_right m hu hR R le_rfl
  rw [hzero, mul_zero] at h
  have hMoment : (∫ y, exp y * g y) = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left (exp_ne_zero _)
  have hI : Integrable (fun y => exp (-|x-y|) * g y) := by
    have hcont : Continuous (fun y : ℝ => exp (-|x-y|)) := by fun_prop
    apply hG.norm.mono' (hcont.aestronglyMeasurable.mul hG.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun y => by
      change ‖exp (-|x-y|) * g y‖ ≤ ‖g y‖
      rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
  have hJ : Integrable (fun y => exp (y-x) * g y) := by
    have he : (fun y => exp (y-x) * g y) = fun y => exp (-x) * (exp y * g y) := by
      funext y
      rw [sub_eq_add_neg, exp_add]
      ring
    rw [he]
    exact (right_moment_integrable m hR u).const_mul _
  have hJ₀ : (∫ y, exp (y-x) * g y) = 0 := by
    simp_rw [sub_eq_add_neg, exp_add, mul_comm (exp _) (exp (-x)), mul_assoc]
    rw [integral_const_mul, hMoment, mul_zero]
  calc
    _ = ∫ y, exp (-|x-y|) * g y := feature_eigenfunction m hu x
    _ = ∫ y, (exp (-|x-y|) * g y - exp (y-x) * g y) := by
      rw [integral_sub hI hJ, hJ₀, sub_zero]
    _ = _ := by
      rw [← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      dsimp only
      by_cases hy : y ≤ x
      · rw [indicator_of_notMem (fun h => not_lt_of_ge hy h.1) _, abs_of_nonneg (sub_nonneg.mpr hy)]
        rw [neg_sub, sub_self]
      by_cases hR' : y ≤ R
      · have hxy : x < y := lt_of_not_ge hy
        rw [indicator_of_mem (show y ∈ Ioc x R from ⟨hxy,hR'⟩),
          abs_of_nonpos (sub_nonpos.mpr hxy.le), neg_neg, sub_mul]
      · rw [indicator_of_notMem (show y ∉ Ioc x R from fun h => hR' h.2)]
        simp [g, hR y (lt_of_not_ge hR')]

theorem feature_eigenvector_eq_zero {μ A R : ℝ} {u : FeatureSpace} (hμ : μ ≠ 0) (hAR : A ≤ R)
    (hSupp : ∀ y ∉ Icc A R, m.value y = 0)
    (hu : m.featureGram u = μ • u) (hzero : packingRep u R = 0) :
    u = 0 := by
  let f := packingRep u
  let g y := m.value y * f y
  have hf : Continuous f := continuous_const.mul (H1.continuous_rep u)
  obtain ⟨C,hC⟩ := m.bounded
  let B := (1+exp (R-A))*C / |μ|
  have hR (y : ℝ) (hy : y > R) : m.value y = 0 :=
    hSupp y (fun h => not_lt_of_ge h.2 hy)
  let F x := ∫ y in x..R, |f y|
  have hnonneg (x : ℝ) (hx : x ∈ Icc A R) : 0 ≤ F x :=
    intervalIntegral.integral_nonneg hx.2 (fun _ _ => abs_nonneg _)
  have hbd (x : ℝ) (hx : x ∈ Icc A R) : |f x| ≤ B * F x := by
    have h := feature_eigenfunction_backward m hu hR hzero hx.2
    change μ * f x = ∫ y in Ioc x R, (exp (x-y)-exp (y-x))*g y at h
    have hK (y : ℝ) (hy : y ∈ Ioc x R) :
        |exp (x-y)-exp (y-x)| ≤ 1+exp (R-A) := by
      have h := abs_sub_le (exp (x-y)) (0:ℝ) (exp (y-x))
      simp only [sub_zero, zero_sub, abs_neg, abs_of_pos (exp_pos _)] at h
      apply h.trans
      exact add_le_add (exp_le_one_iff.mpr (sub_nonpos.mpr hy.1.le))
        (exp_le_exp.mpr (by linarith [hy.2,hx.1]))
    apply le_of_mul_le_mul_right _ (abs_pos.mpr hμ)
    rw [mul_comm |f x|, ← abs_mul, h, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ y in Ioc x R, ‖(exp (x-y)-exp (y-x))*g y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioc x R, ((1+exp (R-A))*C) * |f y| := by
        have hInt : IntegrableOn (fun y => ‖(exp (x-y)-exp (y-x))*g y‖) (Ioc x R) := by
          apply Integrable.norm
          have hcont : Continuous (fun y : ℝ => exp (x-y)-exp (y-x)) := by fun_prop
          apply ((source_integrable m u).norm.const_mul (1+exp (R-A))).integrableOn.mono'
            (hcont.aestronglyMeasurable.mul (source_integrable m u).aestronglyMeasurable).restrict
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          change ‖(exp (x-y)-exp (y-x))*g y‖ ≤ (1+exp (R-A))*‖g y‖
          rw [norm_mul, Real.norm_eq_abs (exp (x-y)-exp (y-x))]
          exact mul_le_mul_of_nonneg_right (hK y hy) (norm_nonneg _)
        apply setIntegral_mono_on hInt
          (((continuous_const.mul hf.abs).intervalIntegrable x R).1) measurableSet_Ioc
        intro y hy
        rw [norm_mul, Real.norm_eq_abs, show g y = m.value y*f y by rfl, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (m.nonneg y)]
        have hprod := mul_le_mul (hK y hy) (hC y) (m.nonneg y) (by positivity : 0 ≤ 1+exp (R-A))
        change |exp (x-y)-exp (y-x)| * (m.value y * |f y|) ≤ ((1+exp (R-A))*C)*|f y|
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hprod (abs_nonneg (f y))
      _ = _ := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hx.2]
        change ((1+exp (R-A))*C)*F x = (B * F x) * |μ|
        dsimp only [B]
        field_simp [abs_ne_zero.mpr hμ]
  have hF (x : ℝ) : HasDerivAt F (-|f x|) x := by
    have hi := hf.abs.intervalIntegrable (μ := volume) x R
    exact intervalIntegral.integral_hasDerivAt_left hi
      hf.abs.aestronglyMeasurable.stronglyMeasurableAtFilter hf.abs.continuousAt
  let H x := exp (B*x)*F x
  have hH (x : ℝ) : HasDerivAt H (exp (B*x)*(B*F x - |f x|)) x := by
    convert (((hasDerivAt_id x).const_mul B).exp.mul (hF x)) using 1
    · rfl
    · simp only [id_eq]
      ring
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc A R)
    (fun x _ => (hH x).continuousAt.continuousWithinAt)
    (fun x _ => (hH x).differentiableAt.differentiableWithinAt)
    (fun x hx => (hH x).deriv.symm ▸
      mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hbd x (interior_subset hx))))
  have hFR : F R = 0 := intervalIntegral.integral_same
  have hfz (x : ℝ) (hx : x ∈ Icc A R) : f x = 0 := by
    have h := hm hx ⟨hAR, le_rfl⟩ hx.2
    change exp (B*x)*F x ≤ exp (B*R)*F R at h
    rw [hFR, mul_zero] at h
    have hh : F x = 0 := le_antisymm (nonpos_of_mul_nonpos_right h (exp_pos _)) (hnonneg x hx)
    have h' := hbd x hx
    rw [hh, mul_zero, abs_nonpos_iff] at h'
    exact h'
  apply H1.rep_injective
  funext x
  have h := feature_eigenfunction m hu x
  have hz : (∫ y, exp (-|x-y|)*(m.value y * f y)) = 0 := by
    rw [← integral_zero ℝ]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ Icc A R
    · simp [hfz y hy]
    · simp [hSupp y hy]
  change μ * f x = _ at h
  rw [hz] at h
  have h0 := (mul_eq_zero.mp h).resolve_left hμ
  unfold f packingRep at h0
  rw [H1.rep_zero, Pi.zero_apply]
  exact (mul_eq_zero.mp h0).resolve_left (sqrt_ne_zero'.mpr (by norm_num))

theorem feature_eigenspace_dimension {μ : ℝ} (hμ : μ ≠ 0) (hm : HasCompactSupport m.value) :
    let S := Module.End.eigenspace m.featureGram.toLinearMap μ
    FiniteDimensional ℝ S ∧ Module.finrank ℝ S ≤ 1 := by
  intro S
  have hK : IsCompact (tsupport m.value) := hm
  obtain ⟨a,ha⟩ := hK.bddBelow
  obtain ⟨R,hR⟩ := hK.bddAbove
  let A := min a R
  have hSupp (y : ℝ) (hy : y ∉ Icc A R) : m.value y = 0 := by
    by_contra! hz
    have hy' : y ∈ tsupport m.value := subset_tsupport _ hz
    exact hy ⟨(min_le_left _ _).trans (ha hy'), hR hy'⟩
  let F : S →ₗ[ℝ] ℝ := (innerSL ℝ (feature R)).toLinearMap.comp S.subtype
  have hker : F.ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    have hzero : packingRep (v:FeatureSpace) R = 0 := by
      rw [← packing_reproducing]
      exact LinearMap.mem_ker.mp hv
    have he : m.featureGram (v:FeatureSpace) = μ • (v:FeatureSpace) :=
      Module.End.mem_eigenspace_iff.mp v.property
    have hz := feature_eigenvector_eq_zero m hμ (min_le_right a R) hSupp he hzero
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext hz)
  have hinj := LinearMap.ker_eq_bot.mp hker
  exact ⟨FiniteDimensional.of_injective F hinj, by
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hinj⟩

private theorem finrank_eq_one_of_equiv {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (e : X ≃ₗ[ℝ] Y) (hfin : FiniteDimensional ℝ X)
    (h : Module.finrank ℝ X ≤ 1) (hne : ∃ y : Y, y ≠ 0) :
    Module.finrank ℝ Y = 1 := by
  let : FiniteDimensional ℝ X := hfin
  let : FiniteDimensional ℝ Y := FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  have hl : 0 < Module.finrank ℝ Y := Module.finrank_pos_iff_exists_ne_zero.mpr hne
  exact le_antisymm (e.finrank_eq.symm.trans_le h) (Nat.succ_le_of_lt hl)

theorem kernel_eigenspace_simple {μ : ℝ} (hμ : μ ≠ 0) (hm : HasCompactSupport m.value)
    (he : Module.End.HasEigenvalue m.kernel.toLinearMap μ) :
    Module.finrank ℝ (Module.End.eigenspace m.kernel.toLinearMap μ) = 1 := by
  obtain ⟨hfin,h⟩ := feature_eigenspace_dimension m hμ hm
  apply finrank_eq_one_of_equiv (m.eigenspaceEquiv hμ) hfin h
  obtain ⟨u, hu, hne⟩ := (Module.End.eigenspace m.kernel.toLinearMap μ).ne_bot_iff.mp he
  exact ⟨⟨u,hu⟩, fun hz => hne (congrArg Subtype.val hz)⟩

end
end PersymmetricExtremals.Chains.Continuum.PackingDensity
