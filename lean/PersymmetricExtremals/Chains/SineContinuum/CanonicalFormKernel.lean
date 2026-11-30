import PersymmetricExtremals.Chains.SineContinuum.CanonicalQuadraticDomain
import PersymmetricExtremals.Chains.SineContinuum.SpatialCanonicalResolvent
import PersymmetricExtremals.Chains.SineContinuum.SpatialDirichletEndpointOrder

namespace PersymmetricExtremals.Chains.SineContinuum

open MeasureTheory Set Filter Real StringMeasure
open scoped Interval Topology

noncomputable section

/-- The kernel of the canonical quadratic form in the probability coordinate. -/
def canonicalFormKernel (q p : ℝ) : ℝ :=
  π * hypergeometricF (min p q) * hypergeometricF (1 - max p q)

private theorem canonical_weight_square {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    spatialWeight p ^ 2 = p * (1 - p) :=
  sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))

private theorem canonical_regular_flux {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    spatialDirichletLeft p = spatialWeight p ^ 2 * deriv hypergeometricF p := by
  rw [spatialDirichletLeft, canonical_weight_square hp]
  rw [show deriv hypergeometricF p = regularSolution.firstDerivative p from
    (regularSolution.hasDerivAt_value p hp).deriv]

/-- The two regular branches are normalized at their respective endpoints. -/
theorem canonicalForm_principal_endpoint_values :
    Tendsto hypergeometricF (𝓝[>] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun p => hypergeometricF (1-p)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
  have hF : hypergeometricF 0 = 1 := ordinaryHypergeometric_zero _ _ _
  have hC := (F_derivative_series (p := 0) (by norm_num)).continuousAt
  constructor
  · rw [← hF]
    exact hC.tendsto.mono_left nhdsWithin_le_nhds
  · have hSub : Continuous (fun p : ℝ => 1 - p) := continuous_const.sub continuous_id
    have hT : Tendsto (fun p : ℝ => 1-p) (𝓝 (1:ℝ)) (𝓝 (0:ℝ)) := by
      simpa only [sub_self] using (hSub.continuousAt (x := (1:ℝ))).tendsto
    change Tendsto (hypergeometricF ∘ fun p => 1-p) (𝓝[<] (1:ℝ)) (𝓝 1)
    simpa only [hF] using (hC.tendsto.comp hT).mono_left
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))

/-- The complementary Wronskian in the normalization of the canonical quadratic form. -/
theorem canonicalForm_weighted_wronskian {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    spatialWeight p ^ 2 *
      (deriv hypergeometricF p * hypergeometricF (1-p) +
        hypergeometricF p * deriv hypergeometricF (1-p)) = 1/π := by
  have h := spatialDirichletLeft_wronskian hp
  rw [canonical_regular_flux hp, canonical_regular_flux (reflect_mem hp)] at h
  rw [canonical_weight_square hp, canonical_weight_square (reflect_mem hp), sub_sub_cancel] at h
  rw [canonical_weight_square hp]
  linear_combination h

/-- The regular weighted derivative has endpoint order one. -/
theorem canonicalForm_principal_endpoint_flux :
    Tendsto (fun p => spatialWeight p ^ 2 * deriv hypergeometricF p / p)
      (𝓝[>] (0:ℝ)) (𝓝 (1/4)) ∧
    Tendsto (fun p =>
      -(spatialWeight p ^ 2 * deriv (fun q => hypergeometricF (1-q)) p) / (1-p))
      (𝓝[<] (1:ℝ)) (𝓝 (1/4)) := by
  obtain ⟨hLeft,hRight⟩ := spatialDirichletLeft_endpoint_order
  constructor
  · refine hLeft.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with p hp
    rw [canonical_regular_flux hp]
  · refine hRight.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with p hp
    rw [spatialHypergeometric_reflected_derivative hp, canonical_regular_flux (reflect_mem hp),
      canonical_weight_square hp, canonical_weight_square (reflect_mem hp), sub_sub_cancel]
    ring

/-- On either side of the source, the flux of the kernel equals the
corresponding branch of the canonical weighted residual. -/
theorem canonicalFormKernel_flux {q p : ℝ} (_hq : q ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioo (0:ℝ) 1) (hpq : p ≠ q) :
    spatialWeight p ^ 2 * deriv (canonicalFormKernel q) p = spatialWeightedResidual q p := by
  rcases lt_or_gt_of_ne hpq with h | h
  · have hD := ((regularSolution.hasDerivAt_value p hp).const_mul π).mul_const
      (hypergeometricF (1-q))
    have hK : HasDerivAt (canonicalFormKernel q)
        (π * regularSolution.firstDerivative p * hypergeometricF (1-q)) p := by
      refine hD.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with x hx
      change x < q at hx
      change canonicalFormKernel q x = π * hypergeometricF x * hypergeometricF (1-q)
      simp only [canonicalFormKernel, min_eq_left hx.le, max_eq_right hx.le]
    rw [hK.deriv, spatialWeightedResidual, ite_eq_left h.le, spatialDirichletLeft, canonical_weight_square hp]
    ring
  · have hD := ((regularSolution.hasDerivAt_value _ (reflect_mem hp)).comp p
      ((hasDerivAt_id p).const_sub 1)).const_mul (π * hypergeometricF q)
    have hK : HasDerivAt (canonicalFormKernel q)
        (π * hypergeometricF q * (regularSolution.firstDerivative (1-p) * (-1))) p := by
      refine hD.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with x hx
      change q < x at hx
      change canonicalFormKernel q x = π * hypergeometricF q * hypergeometricF (1-x)
      simp only [canonicalFormKernel, min_eq_right hx.le, max_eq_left hx.le]
    rw [hK.deriv, spatialWeightedResidual, ite_eq_right h.not_ge, spatialDirichletLeft,
      canonical_weight_square hp, sub_sub_cancel]
    ring

/-- The cut flux has a downward unit jump at the source. -/
theorem canonicalFormKernel_flux_jump {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    -π * hypergeometricF q * spatialDirichletLeft (1-q) -
      π * hypergeometricF (1-q) * spatialDirichletLeft q = -1 := by
  have h := spatialDirichletLeft_wronskian hq
  have hπ : π * (1/π) = 1 := mul_one_div_cancel pi_ne_zero
  linear_combination -π*h-hπ

private theorem canonicalForm_flux_product {g A B : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hg : CanonicalQuadraticDomain g)
    (hAB : ∀ p ∈ Ioo (0:ℝ) 1, HasDerivAt A (B p) p)
    (hB : ContinuousOn B (Ioo (0:ℝ) 1)) :
    (∫ p in a..b, deriv g p * A p + g p * B p) = g b * A b - g a * A a := by
  have hSub : uIcc a b ⊆ Ioo (0:ℝ) 1 := by
    intro p hp
    exact ⟨(lt_min ha.1 hb.1).trans_le hp.1, hp.2.trans_lt (max_lt ha.2 hb.2)⟩
  have hAdiff : ContDiffOn ℝ 1 A (Ioo (0:ℝ) 1) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun p hp => (hAB p hp).differentiableAt.differentiableWithinAt, ?_⟩
    exact hB.congr (fun p hp => ((hAB p hp).hasDerivWithinAt.derivWithin
      (isOpen_Ioo.uniqueDiffOn p hp)))
  have hAC := (hAdiff.mono hSub).absolutelyContinuousOnInterval
  rw [← (hg.locallyAC a ha b hb).integral_deriv_mul_eq_sub hAC]
  apply intervalIntegral.integral_congr
  intro p hp
  change deriv g p * A p + g p * B p = deriv g p * A p + g p * deriv A p
  rw [(hAB p (hSub hp)).deriv]

/-- On compact intervals spanning the source, integration by parts gives
evaluation and the two exterior boundary terms with the correct signs. -/
theorem canonicalFormKernel_truncated_reproduces {g : ℝ → ℝ}
    (hg : CanonicalQuadraticDomain g) {a q b : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    let A := fun p => π * hypergeometricF (1-q) * spatialDirichletLeft p
    let B := fun p => -π * hypergeometricF q * spatialDirichletLeft (1-p)
    (∫ p in a..q, deriv g p * A p + g p * (π * hypergeometricF (1-q) * hypergeometricF p / 4)) +
      (∫ p in q..b, deriv g p * B p + g p * (π * hypergeometricF q * hypergeometricF (1-p) / 4)) =
        g q - g a * A a + g b * B b := by
  intro A B
  have hL (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : HasDerivAt A
      (π * hypergeometricF (1-q) * hypergeometricF p / 4) p := by
    exact ((spatialDirichletLeft_hasDerivAt hp).const_mul
      (π * hypergeometricF (1-q))).congr_deriv (by ring)
  have hR (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : HasDerivAt B
      (π * hypergeometricF q * hypergeometricF (1-p) / 4) p := by
    exact ((((spatialDirichletLeft_hasDerivAt (reflect_mem hp)).comp p
      ((hasDerivAt_id p).const_sub 1)).const_mul (-π * hypergeometricF q))).congr_deriv (by ring)
  have hF : ContinuousOn hypergeometricF (Ioo (0:ℝ) 1) :=
    spatialRegular_continuousOn.mono Ioo_subset_Ico_self
  have hF' : ContinuousOn (fun p => hypergeometricF (1-p)) (Ioo (0:ℝ) 1) :=
    hF.comp (continuous_const.sub continuous_id).continuousOn (fun _ => reflect_mem)
  have hLCont := (hF.const_mul (π * hypergeometricF (1-q))).div_const 4
  have hRCont := (hF'.const_mul (π * hypergeometricF q)).div_const 4
  rw [canonicalForm_flux_product ha hq hg hL hLCont,
    canonicalForm_flux_product hq hb hg hR hRCont]
  have hJump : B q - A q = -1 := canonicalFormKernel_flux_jump hq
  linear_combination -g q * hJump

private theorem canonicalForm_endpoint_test {g : ℝ → ℝ} (hg : CanonicalQuadraticDomain g)
    {L : Filter ℝ} {r : ℝ → ℝ} (hr : Tendsto r L (𝓝 0))
    (hLoc : ∀ᶠ p in L, p ∈ Ioo (0:ℝ) 1 ∧ 0 ≤ r p ∧ r p ≤ 2 * (p*(1-p))) :
    Tendsto (fun p => g p * r p) L (𝓝 0) := by
  obtain ⟨C,hC,hgB⟩ := canonicalQuadratic_domain_log_growth hg
  have hAbs : ∀ᶠ p in L, |g p * r p| ≤ sqrt (2*C*r p) := by
    filter_upwards [hLoc] with p hp
    let x := p*(1-p)
    have hx₀ : 0 < x := mul_pos hp.1.1 (sub_pos.mpr hp.1.2)
    have hx₁ : x ≤ 1 := by
      change p * (1-p) ≤ 1
      nlinarith [sq_nonneg (p-1/2)]
    have hxlog : 1 + |log x| ≤ x⁻¹ := by
      rw [abs_of_nonpos (log_nonpos hx₀.le hx₁), ← log_inv]
      linarith only [log_le_sub_one_of_pos (inv_pos.mpr hx₀)]
    have hgB' : (g p)^2 ≤ C*x⁻¹ := by
      have h := (hgB p hp.1).trans (mul_le_mul_of_nonneg_left hxlog hC.le)
      simpa only [sq_abs] using h
    have hrBound : r p / x ≤ 2 := (div_le_iff₀ hx₀).2 hp.2.2
    apply abs_le_sqrt
    calc
      (g p*r p)^2 ≤ C*x⁻¹*(r p)^2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hgB' (sq_nonneg _)
      _ = (C*r p)*(r p/x) := by rw [div_eq_mul_inv]; ring
      _ ≤ 2*C*r p := by
        have h := mul_le_mul_of_nonneg_left hrBound (mul_nonneg hC.le hp.2.1)
        linarith only [h]
  have hSqrt : Tendsto (fun p => sqrt (2*C*r p)) L (𝓝 0) := by
    have h := (continuous_const.mul continuous_id : Continuous (fun x : ℝ => 2*C*x)).sqrt
    have hT : Tendsto (fun x : ℝ => sqrt (2*C*x)) (𝓝 0) (𝓝 (sqrt (2*C*0))) :=
      h.continuousAt.tendsto
    change Tendsto ((fun x : ℝ => sqrt (2*C*x)) ∘ r) L (𝓝 0)
    simpa only [mul_zero, sqrt_zero] using hT.comp hr
  have hNeg : Tendsto (fun p => -(sqrt (2*C*r p))) L (𝓝 0) := by
    simpa only [neg_zero] using hSqrt.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hNeg hSqrt
    (hAbs.mono fun _ h => (abs_le.mp h).1) (hAbs.mono fun _ h => (abs_le.mp h).2)

/-- Form-domain test functions kill the weighted flux at either exterior endpoint. -/
theorem canonicalForm_boundary_vanishes {g : ℝ → ℝ} (hg : CanonicalQuadraticDomain g) :
    Tendsto (fun p => g p * spatialDirichletLeft p) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun p => g p * spatialDirichletLeft (1-p)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  obtain ⟨hLeft,hRight⟩ := spatialDirichletLeft_endpoint_order
  have hl : Tendsto (fun p => p) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto (fun p : ℝ => 1-p) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    have h : Continuous (fun p : ℝ => 1-p) := continuous_const.sub continuous_id
    simpa only [sub_self] using (h.continuousAt (x := (1:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  have hl' := canonicalForm_endpoint_test hg hl (by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with p hp
    exact ⟨⟨hp.1, hp.2.trans (by norm_num)⟩, hp.1.le, by nlinarith [mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)]⟩)
  have hr' := canonicalForm_endpoint_test hg hr (by
    filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ) < 1 by norm_num)] with p hp
    exact ⟨⟨(by norm_num : (0:ℝ) < 1/2).trans hp.1, hp.2⟩, sub_nonneg.mpr hp.2.le,
      by nlinarith [mul_nonneg (sub_nonneg.mpr hp.2.le) (sub_nonneg.mpr hp.1.le)]⟩)
  have hl'' := hl'.mul hLeft
  have hr'' := hr'.mul hRight
  constructor
  · rw [zero_mul] at hl''
    refine hl''.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp₀ : p ≠ 0 := (show 0 < p from hp).ne'
    field_simp [hp₀]
  · rw [zero_mul] at hr''
    refine hr''.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp₀ : 1-p ≠ 0 := (sub_pos.mpr (show p < 1 from hp)).ne'
    field_simp [hp₀]

theorem canonicalForm_boundary_vanishes_literal {g : ℝ → ℝ}
    (hg : CanonicalQuadraticDomain g) :
    Tendsto (fun p => g p * (spatialWeight p^2 * deriv hypergeometricF p))
      (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun p => g p * (spatialWeight p^2 * deriv (fun q => hypergeometricF (1-q)) p))
      (𝓝[<] (1:ℝ)) (𝓝 0) := by
  obtain ⟨hL,hR⟩ := canonicalForm_boundary_vanishes hg
  constructor
  · refine hL.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with p hp
    rw [canonical_regular_flux hp]
  · have hR' := hR.neg
    rw [neg_zero] at hR'
    refine hR'.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with p hp
    rw [canonical_regular_flux (reflect_mem hp), spatialHypergeometric_reflected_derivative hp,
      canonical_weight_square hp, canonical_weight_square (reflect_mem hp), sub_sub_cancel]
    ring

end
end PersymmetricExtremals.Chains.SineContinuum
