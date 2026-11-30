import PersymmetricExtremals.Chains.SineContinuum.CanonicalQuadraticDomain
import PersymmetricExtremals.Chains.SineContinuum.SpatialCanonicalResolvent
import PersymmetricExtremals.Chains.StringMeasure.BridgeCutAdjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory StringMeasure InnerProductSpace
open scoped Interval ENNReal InnerProductSpace
noncomputable section

private theorem canonicalPoint_embedding : MeasurableEmbedding (Subtype.val : UnitPoint → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ioo

private theorem canonicalPoint_memLp {f : ℝ → ℝ} :
    MemLp f 2 unitMeasure ↔ MemLp (fun p : UnitPoint => f p) 2 canonicalBridgeMeasure := by
  rw [← canonicalBridgeMeasure_map]
  exact canonicalPoint_embedding.memLp_map_measure_iff

private theorem canonicalPoint_ae {P : ℝ → Prop} :
    (∀ᵐ p ∂unitMeasure, P p) ↔ ∀ᵐ p ∂canonicalBridgeMeasure, P (p : UnitPoint) := by
  rw [← canonicalBridgeMeasure_map]
  exact canonicalPoint_embedding.ae_map_iff

private def canonicalExtend (φ : BridgeL2 canonicalBridgeMeasure) : ℝ → ℝ :=
  Function.extend (Subtype.val : UnitPoint → ℝ) (⇑φ) 0

private theorem canonicalExtend_apply (φ : BridgeL2 canonicalBridgeMeasure) (p : UnitPoint) :
    canonicalExtend φ p=φ p :=
  Subtype.val_injective.extend_apply _ _ p

private theorem canonicalExtend_memLp (φ : BridgeL2 canonicalBridgeMeasure) :
    MemLp (canonicalExtend φ) 2 unitMeasure := by
  apply canonicalPoint_memLp.2
  simpa only [canonicalExtend_apply] using Lp.memLp φ

/-- The article's weighted derivative, as an element of the canonical cut space. -/
def canonicalWeightedSlope (f : ℝ → ℝ) (hf : CanonicalQuadraticDomain f) :
    BridgeL2 canonicalBridgeMeasure :=
  (canonicalPoint_memLp.1 hf.weightedDerivative).toLp
    (fun p : UnitPoint => spatialWeight p*deriv f p)

theorem canonicalWeightedSlope_coeFn (f : ℝ → ℝ) (hf : CanonicalQuadraticDomain f) :
    canonicalWeightedSlope f hf =ᵐ[canonicalBridgeMeasure]
      fun p : UnitPoint => spatialWeight p*deriv f p :=
  (canonicalPoint_memLp.1 hf.weightedDerivative).coeFn_toLp

private theorem canonicalWeightedSlope_ae (f : ℝ → ℝ) (hf : CanonicalQuadraticDomain f) :
    canonicalExtend (canonicalWeightedSlope f hf) =ᵐ[unitMeasure]
      fun p => spatialWeight p*deriv f p := by
  apply canonicalPoint_ae.2
  simp only [canonicalExtend_apply]
  exact (canonicalPoint_memLp.1 hf.weightedDerivative).coeFn_toLp

private def canonicalPrimitiveSlope (φ : BridgeL2 canonicalBridgeMeasure) (p : ℝ) : ℝ :=
  canonicalExtend φ p/spatialWeight p

private theorem canonicalCutPair_interval (φ : BridgeL2 canonicalBridgeMeasure) {a b : ℝ}
    (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) :
    IntervalIntegrable (canonicalPrimitiveSlope φ) volume a b ∧
    bridgeCutPair canonicalBridgeMeasure φ b-bridgeCutPair canonicalBridgeMeasure φ a =
      ∫ p in a..b, canonicalPrimitiveSlope φ p := by
  wlog hab : a≤b generalizing a b
  · obtain ⟨hi,he⟩ := this hb ha (le_of_not_ge hab)
    refine ⟨hi.symm,?_⟩
    rw [intervalIntegral.integral_symm,← he]
    ring
  let P (p : ℝ) := (Ioc a b).indicator (canonicalPrimitiveSlope φ) p
  let L (p : UnitPoint) := φ p*bridgeTest a p
  let R (p : UnitPoint) := φ p*bridgeTest b p
  have hL : Integrable L canonicalBridgeMeasure :=
    (Lp.memLp φ).integrable_mul (bridgeCut_memLp canonicalBridgeMeasure ⟨a,ha⟩)
  have hR : Integrable R canonicalBridgeMeasure :=
    (Lp.memLp φ).integrable_mul (bridgeCut_memLp canonicalBridgeMeasure ⟨b,hb⟩)
  have hE (p : UnitPoint) : P p = R p-L p := by
    change (Ioc a b).indicator _ (p:ℝ) = φ p*bridgeTest b p-φ p*bridgeTest a p
    by_cases hap : a<(p:ℝ)
    · by_cases hbp : b<(p:ℝ)
      · simp [hap,hbp,bridgeTest,not_le_of_gt hbp]
      · simp only [indicator_apply,mem_Ioc,mem_Iio,hap,hbp,not_lt.mp hbp,and_self,↓reduceIte,
          bridgeTest,canonicalPrimitiveSlope,canonicalExtend_apply]
        change φ p/bridgeWeight p = _
        ring
    · have hbp : ¬b<(p:ℝ) := fun h => hap (hab.trans_lt h)
      simp [hap,hbp,bridgeTest]
  have hI : Integrable P unitMeasure := by
    rw [← canonicalBridgeMeasure_map,canonicalPoint_embedding.integrable_map_iff]
    convert hR.sub hL using 1
    exact funext hE
  have hSubset : Ioc a b ⊆ Ioo (0:ℝ) 1 :=
    fun _ p => ⟨ha.1.trans p.1,p.2.trans_lt hb.2⟩
  have hRestrict : unitMeasure.restrict (Ioc a b)=volume.restrict (Ioc a b) := by
    rw [unitMeasure, Measure.restrict_restrict_of_subset hSubset]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn, ← hRestrict]
    exact (integrable_indicator_iff measurableSet_Ioc).1 hI
  · change (∫ p, R p ∂canonicalBridgeMeasure)-(∫ p, L p ∂canonicalBridgeMeasure)=_
    rw [← integral_sub hR hL]
    calc
      _ = ∫ p : UnitPoint, P p ∂canonicalBridgeMeasure :=
        integral_congr_ae (ae_of_all _ fun p => (hE p).symm)
      _ = ∫ p, P p ∂unitMeasure := canonicalBridgeMeasure_integral P
      _ = _ := by
        show (∫ p, (Ioc a b).indicator (canonicalPrimitiveSlope φ) p ∂unitMeasure) = _
        rw [integral_indicator measurableSet_Ioc, hRestrict, intervalIntegral.integral_of_le hab]

private theorem canonicalCutPair_locallyAC (φ : BridgeL2 canonicalBridgeMeasure)
    {a b : ℝ} (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) :
    AbsolutelyContinuousOnInterval (bridgeCutPair canonicalBridgeMeasure φ) a b := by
  let g := bridgeCutPair canonicalBridgeMeasure φ
  have hU : uIcc a b ⊆ Ioo (0:ℝ) 1 :=
    OrdConnected.uIcc_subset inferInstance ha hb
  have hI := (canonicalCutPair_interval φ ha hb).1
  have hP := hI.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hC : AbsolutelyContinuousOnInterval (fun _ : ℝ => g a) a b :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => g a)).contDiffOn.absolutelyContinuousOnInterval
  apply (hC.fun_add hP).congr
  intro x hx
  have he := (canonicalCutPair_interval φ ha (hU hx)).2
  change g a+(∫ t in a..x, canonicalPrimitiveSlope φ t)=g x
  linarith only [he]

private theorem canonicalCutPair_hasDeriv_ae (φ : BridgeL2 canonicalBridgeMeasure) :
    ∀ᵐ p ∂unitMeasure,
      HasDerivAt (bridgeCutPair canonicalBridgeMeasure φ) (canonicalPrimitiveSlope φ p) p := by
  let g := bridgeCutPair canonicalBridgeMeasure φ
  let J := { j : ℚ×ℚ // (j.1:ℝ)∈Ioo (0:ℝ) 1 ∧ (j.2:ℝ)∈Ioo (0:ℝ) 1 }
  let U (j : J) := Ioo (j.1.1:ℝ) (j.1.2:ℝ)
  have hCover : Ioo (0:ℝ) 1 = ⋃ j : J, U j := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha₀,hax⟩ := exists_rat_btwn hx.1
      obtain ⟨b,hxb,hb₁⟩ := exists_rat_btwn hx.2
      exact mem_iUnion.2 ⟨⟨(a,b),⟨ha₀,hax.trans hx.2⟩,⟨hx.1.trans hxb,hb₁⟩⟩,hax,hxb⟩
    · rintro hx
      obtain ⟨j,hj⟩ := mem_iUnion.1 hx
      exact ⟨j.property.1.1.trans hj.1,hj.2.trans j.property.2.2⟩
  rw [unitMeasure,hCover]
  apply (ae_restrict_iUnion_iff U _).2
  intro j
  let a : ℝ := j.1.1
  let b : ℝ := j.1.2
  have ha : a∈Ioo (0:ℝ) 1 := j.property.1
  have hb : b∈Ioo (0:ℝ) 1 := j.property.2
  have hFTC := (canonicalCutPair_interval φ ha hb).1.ae_hasDerivAt_integral
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (U j)),
    ae_restrict_of_ae hFTC] with x hx hDer
  change x∈Ioo a b at hx
  have hab := hx.1.trans hx.2
  have hD := hDer (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hx) a left_mem_uIcc
  apply (hD.const_add (g a)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  have he := (canonicalCutPair_interval φ ha ⟨ha.1.trans hy.1,hy.2.trans hb.2⟩).2
  change g y=g a+(∫ p in a..y, canonicalPrimitiveSlope φ p)
  linarith only [he]

private theorem canonicalCutPair_weightedDerivative_ae (φ : BridgeL2 canonicalBridgeMeasure) :
    (fun p => spatialWeight p*deriv (bridgeCutPair canonicalBridgeMeasure φ) p) =ᵐ[unitMeasure]
      canonicalExtend φ := by
  filter_upwards [canonicalCutPair_hasDeriv_ae φ,
    (show ∀ᵐ p ∂unitMeasure, p∈Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo)]
    with p hp hs
  rw [hp.deriv]
  change spatialWeight p*(canonicalExtend φ p/spatialWeight p)=canonicalExtend φ p
  have hw : spatialWeight p ≠ 0 := (bridgeWeight_pos hs).ne'
  field_simp

/-- Every canonical cut-space vector is the slope of a function in the printed form domain. -/
theorem canonicalWeightedSlope_surjective_centered (φ : BridgeL2 canonicalBridgeMeasure) :
    ∃ f : ℝ → ℝ, ∃ hf : CanonicalQuadraticDomain f, canonicalWeightedSlope f hf=φ ∧
      (∫ q, f q ∂unitMeasure)=0 := by
  let f := bridgeCutPair canonicalBridgeMeasure φ
  have he := canonicalCutPair_weightedDerivative_ae φ
  have hf : CanonicalQuadraticDomain f :=
    ⟨fun _ ha _ hb => canonicalCutPair_locallyAC φ ha hb,
      (canonicalExtend_memLp φ).ae_eq he.symm,
      (bridgeCutPair_mass canonicalBridgeMeasure φ).1⟩
  refine ⟨f,hf,Lp.ext ?_,(bridgeCutPair_mass canonicalBridgeMeasure φ).2.1⟩
  have h := (canonicalWeightedSlope_ae f hf).trans he
  have h' := canonicalPoint_ae.1 h
  simp only [canonicalExtend_apply] at h'
  exact h'

theorem canonicalWeightedSlope_surjective (φ : BridgeL2 canonicalBridgeMeasure) :
    ∃ f : ℝ → ℝ, ∃ hf : CanonicalQuadraticDomain f, canonicalWeightedSlope f hf=φ := by
  obtain ⟨f,hf,he,_⟩ := canonicalWeightedSlope_surjective_centered φ
  exact ⟨f,hf,he⟩

theorem canonicalWeightedSlope_add_const {f : ℝ → ℝ} (hf : CanonicalQuadraticDomain f)
    (c : ℝ) : ∃ hg : CanonicalQuadraticDomain (fun p => f p+c),
      canonicalWeightedSlope (fun p => f p+c) hg=canonicalWeightedSlope f hf := by
  have hg : CanonicalQuadraticDomain (fun p => f p+c) :=
    ⟨fun a ha b hb => (hf.locallyAC a ha b hb).fun_add
      ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => c)).contDiffOn.absolutelyContinuousOnInterval),
      by simpa only [deriv_add_const] using hf.weightedDerivative,
      hf.function.add (memLp_const c)⟩
  refine ⟨hg,Lp.ext ?_⟩
  have he : canonicalExtend (canonicalWeightedSlope (fun p => f p+c) hg) =ᵐ[unitMeasure]
      canonicalExtend (canonicalWeightedSlope f hf) := by
    apply (canonicalWeightedSlope_ae (fun p => f p+c) hg).trans
    simpa only [deriv_add_const] using (canonicalWeightedSlope_ae f hf).symm
  have h' := canonicalPoint_ae.1 he
  simp only [canonicalExtend_apply] at h'
  exact h'

private theorem canonicalCutPair_eq_centered (f : ℝ → ℝ) (hf : CanonicalQuadraticDomain f)
    {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    bridgeCutPair canonicalBridgeMeasure (canonicalWeightedSlope f hf) p =
      f p-∫ q, f q ∂unitMeasure := by
  let φ := canonicalWeightedSlope f hf
  let g := bridgeCutPair canonicalBridgeMeasure φ
  have hmean := (bridgeCutPair_mass canonicalBridgeMeasure φ).2.1
  have hg : Integrable g unitMeasure := (bridgeCutPair_mass canonicalBridgeMeasure φ).1.integrable
    (by norm_num)
  have hif : Integrable f unitMeasure := hf.function.integrable (by norm_num)
  have hD {a b : ℝ} (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) (hab : a≤b) :
      g b-g a=f b-f a := by
    rw [(canonicalCutPair_interval φ ha hb).2, ← (hf.locallyAC a ha b hb).integral_deriv_eq_sub,
      intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
    have hInc : Ioc a b ⊆ Ioo (0:ℝ) 1 :=
      fun _ q => ⟨ha.1.trans q.1,q.2.trans_lt hb.2⟩
    have hAE := ae_restrict_of_ae_restrict_of_subset hInc (canonicalWeightedSlope_ae f hf)
    apply integral_congr_ae
    filter_upwards [hAE,ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc a b))]
      with q hq hqI
    change canonicalExtend φ q/spatialWeight q=deriv f q
    rw [hq]
    exact mul_div_cancel_left₀ _ (bridgeWeight_pos (hInc hqI)).ne'
  have hE (q : ℝ) (hq : q∈Ioo (0:ℝ) 1) : f q-g q=f p-g p := by
    rcases le_total p q with h | h
    · linarith only [hD hp hq h]
    · linarith only [hD hq hp h]
  have hC : (∫ q, f q ∂unitMeasure)=f p-g p := by
    calc
      _ = ∫ q, f q-g q ∂unitMeasure := by rw [integral_sub hif hg,hmean,sub_zero]
      _ = ∫ _ : ℝ, f p-g p ∂unitMeasure := by
        apply integral_congr_ae
        filter_upwards [(show ∀ᵐ q ∂unitMeasure, q∈Ioo (0:ℝ) 1 from
          ae_restrict_mem measurableSet_Ioo)] with q hq
        exact hE q hq
      _ = _ := by rw [integral_const,probReal_univ,one_smul]
  change g p=f p-_
  linarith only [hC]

/-- Point evaluation and variance identities for the canonical form domain. -/
theorem canonicalWeightedSlope_pairings (f : ℝ → ℝ) (hf : CanonicalQuadraticDomain f) :
    (∀ p : UnitPoint, ⟪bridgeCut canonicalBridgeMeasure p,canonicalWeightedSlope f hf⟫_ℝ =
      f p-∫ q, f q ∂unitMeasure) ∧
    ⟪canonicalWeightedSlope f hf,
      bridgeIntegralOperator canonicalBridgeMeasure (canonicalWeightedSlope f hf)⟫_ℝ =
      (∫ q, (f q)^2 ∂unitMeasure)-(∫ q, f q ∂unitMeasure)^2 := by
  let φ := canonicalWeightedSlope f hf
  let c := ∫ q, f q ∂unitMeasure
  refine ⟨fun p => (bridgeCutPair_eq_inner canonicalBridgeMeasure φ p).symm.trans
    (canonicalCutPair_eq_centered f hf p.property),?_⟩
  have hfI : Integrable f unitMeasure := hf.function.integrable (by norm_num)
  have hf2 : Integrable (fun p => (f p)^2) unitMeasure := by
    refine (hf.function.integrable_mul hf.function).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.mul_apply, pow_two]
  have hEq : (∫ p, (bridgeCutPair canonicalBridgeMeasure φ p)^2 ∂unitMeasure) =
      ∫ p, (f p-c)^2 ∂unitMeasure := by
    apply integral_congr_ae
    filter_upwards [(show ∀ᵐ p ∂unitMeasure, p∈Ioo (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Ioo)] with p hp
    rw [canonicalCutPair_eq_centered f hf hp]
  change ⟪φ,bridgeIntegralOperator canonicalBridgeMeasure φ⟫_ℝ=_
  rw [(bridgeCutPair_mass canonicalBridgeMeasure φ).2.2,hEq]
  have hPoly (p : ℝ) : (f p-c)^2=(f p)^2-2*c*f p+c^2 := by ring
  simp_rw [hPoly]
  rw [integral_add (f := fun p => f p^2-2*c*f p) (g := fun _ => c^2)
      (hf2.sub (hfI.const_mul (2*c))) (integrable_const _),
    integral_sub (f := fun p => f p^2) (g := fun p => 2*c*f p) hf2 (hfI.const_mul (2*c)),integral_const_mul,integral_const,probReal_univ,
    one_smul]
  change (∫ p, (f p)^2 ∂unitMeasure)-2*c*c+c^2=(∫ p, (f p)^2 ∂unitMeasure)-c^2
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
