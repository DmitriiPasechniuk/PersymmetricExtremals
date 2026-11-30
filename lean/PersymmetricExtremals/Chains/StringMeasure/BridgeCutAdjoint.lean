import PersymmetricExtremals.Chains.StringMeasure.CutResidualVariational
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

namespace PersymmetricExtremals.Chains.StringMeasure

open Real Set Filter MeasureTheory InnerProductSpace
open scoped InnerProductSpace ENNReal
noncomputable section

private theorem bridgeTest_feature_integrals (s : UnitPoint) :
    (∫ p, bridgeTest p s ∂unitMeasure)=0 ∧
    (∫ p, ‖bridgeTest p s‖ ∂unitMeasure)≤1 := by
  let I := (Iio (s:ℝ)).indicator (fun _ : ℝ => (1:ℝ))
  let w := bridgeWeight (s:ℝ)
  have hw : 0<w := bridgeWeight_pos s.property
  have hI : Integrable I unitMeasure := (integrable_const _).indicator measurableSet_Iio
  have hIs : (∫ p, I p ∂unitMeasure)=(s:ℝ) := by
    change (∫ p, (Iio (s:ℝ)).indicator (1:ℝ→ℝ) p ∂unitMeasure)=(s:ℝ)
    rw [integral_indicator_one measurableSet_Iio,measureReal_def,unitMeasure,
      Measure.restrict_apply measurableSet_Iio,
      show Iio (s:ℝ) ∩ Ioo (0:ℝ) 1=Ioo 0 (s:ℝ) from by
        ext z
        simp only [mem_inter_iff,mem_Iio,mem_Ioo]
        exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans s.property.2⟩⟩,
      Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal s.property.1.le]
  constructor
  · change (∫ p, ((s:ℝ)-I p)/w ∂unitMeasure)=0
    rw [integral_div,integral_sub (integrable_const _) hI,hIs,integral_const,
      probReal_univ,one_smul,sub_self,zero_div]
  · have hE (p : ℝ) : ‖bridgeTest p s‖=((s:ℝ)+(1-2*(s:ℝ))*I p)/w := by
      unfold bridgeTest
      change ‖((s:ℝ)-I p)/w‖=_
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hw]
      congr 1
      by_cases hp : p<(s:ℝ)
      · simp only [I,indicator_apply,mem_Iio,hp,↓reduceIte,
          abs_of_nonpos (sub_nonpos.mpr s.property.2.le)]
        ring
      · simp only [I,indicator_apply,mem_Iio,hp,↓reduceIte,sub_zero,
          abs_of_nonneg s.property.1.le,mul_zero,add_zero]
    simp_rw [hE]
    rw [integral_div,integral_add (integrable_const _) (hI.const_mul _),
      integral_const_mul,hIs,integral_const,probReal_univ,one_smul]
    have hsq : w^2=(s:ℝ)*(1-(s:ℝ)) :=
      sq_sqrt (mul_nonneg s.property.1.le (sub_nonneg.mpr s.property.2.le))
    have hW : w≤1/2 := (sq_le_sq₀ hw.le (by norm_num)).1 (by
      nlinarith only [hsq,sq_nonneg ((s:ℝ)-1/2)])
    have he : ((s:ℝ)+(1-2*(s:ℝ))*(s:ℝ))/w=2*w := by
      apply (div_eq_iff hw.ne').2
      nlinarith only [hsq]
    rw [he]
    linarith only [hW]

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

/-- The pointwise pairing with the cut, extended by its integral
to real arguments. The relevant ambient measure is the open unit interval. -/
def bridgeCutPair (φ : BridgeL2 θ) (p : ℝ) : ℝ :=
  ∫ s, φ s * bridgeTest p s ∂θ

theorem bridgeCutPair_eq_inner (φ : BridgeL2 θ) (p : UnitPoint) :
    bridgeCutPair θ φ p=⟪bridgeCut θ p,φ⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(bridgeCut_memLp θ p).coeFn_toLp] with s hs
  change bridgeCut θ p s=bridgeTest p s at hs
  simp [hs,RCLike.inner_apply]

private theorem bridgeCutPair_joint_integrable (φ : BridgeL2 θ) :
    Integrable (fun x : UnitPoint×ℝ => φ x.1*bridgeTest x.2 x.1)
      (θ.prod unitMeasure) := by
  let F (x : UnitPoint×ℝ) := φ x.1*bridgeTest x.2 x.1
  have hS : Measurable (fun x : UnitPoint×ℝ => (x.1:ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hTest : Measurable (fun x : UnitPoint×ℝ => bridgeTest x.2 x.1) := by
    have hI : Measurable (fun x : UnitPoint×ℝ => if x.2<(x.1:ℝ) then (1:ℝ) else 0) :=
      measurable_const.ite (measurableSet_lt measurable_snd hS) measurable_const
    have hW : Continuous bridgeWeight := by unfold bridgeWeight; fun_prop
    have h := (hS.sub hI).div (hW.measurable.comp hS)
    convert h using 1
    funext x
    simp only [bridgeTest,indicator_apply,mem_Iio,Pi.div_apply,Pi.sub_apply,Function.comp_apply]
  have hM : AEStronglyMeasurable F (θ.prod unitMeasure) :=
    (((Lp.stronglyMeasurable φ).measurable.comp measurable_fst).mul hTest).aestronglyMeasurable
  have hφ := (Lp.memLp φ).integrable (by norm_num : (1:ℝ≥0∞)≤2)
  refine (integrable_prod_iff hM).2 ⟨ae_of_all _ fun s => ?_,?_⟩
  · show Integrable (fun y => φ s*bridgeTest y s) unitMeasure
    exact ((bridgeTest_memLp s.property).integrable (by norm_num)).const_mul _
  · apply hφ.norm.mono' hM.norm.integral_prod_right'
    refine ae_of_all _ fun s => ?_
    have h1 : (∫ y, ‖F (s,y)‖ ∂unitMeasure) = ‖φ s‖*∫ y, ‖bridgeTest y s‖ ∂unitMeasure := by
      simp only [F,norm_mul]
      exact integral_const_mul _ _
    have h2 : 0 ≤ ‖φ s‖*∫ y, ‖bridgeTest y s‖ ∂unitMeasure :=
      mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    rw [h1,Real.norm_eq_abs,abs_of_nonneg h2]
    exact mul_le_of_le_one_right (norm_nonneg _) (bridgeTest_feature_integrals s).2

private theorem bridgeCut_adjoint_bochner (φ : BridgeL2 θ) :
    (bridgeSampling θ).adjoint φ=∫ s, φ s • bridgeRepresenter s ∂θ := by
  have hφ := (Lp.memLp φ).integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hI : Integrable (fun s => φ s • bridgeRepresenter s) θ :=
    hφ.norm.mono' (hφ.aestronglyMeasurable.smul bridgeRepresenter_continuous.aestronglyMeasurable)
      (ae_of_all _ fun s => by rw [norm_smul,bridgeRepresenter_norm,mul_one])
  apply ext_inner_right ℝ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,
    real_inner_comm f (∫ s, φ s • bridgeRepresenter s ∂θ),← integral_inner hI]
  apply integral_congr_ae
  filter_upwards [bridgeSampling_values θ f] with s hs
  change ⟪φ s,bridgeSampling θ f s⟫_ℝ=⟪f,φ s • bridgeRepresenter s⟫_ℝ
  rw [hs,real_inner_comm (φ s • bridgeRepresenter s) f,
    real_inner_smul_left (bridgeRepresenter s) f (φ s),← bridgeSpace_apply f s]
  simp [RCLike.inner_apply,mul_comm]

/-- The ambient representative of the sampling adjoint is the
pointwise cut pairing almost everywhere in the probability coordinate. -/
theorem bridgeCut_adjoint_ae (φ : BridgeL2 θ) :
    (((bridgeSampling θ).adjoint φ : bridgeSpace) : BridgeAmbient) =ᵐ[unitMeasure]
      bridgeCutPair θ φ := by
  let v : bridgeSpace := (bridgeSampling θ).adjoint φ
  let a : BridgeAmbient := v
  let F := fun x : UnitPoint×ℝ => φ x.1*bridgeTest x.2 x.1
  have hF : Integrable F (θ.prod unitMeasure) := bridgeCutPair_joint_integrable θ φ
  have ha := (Lp.memLp a).integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hf : Integrable (bridgeCutPair θ φ) unitMeasure := hF.integral_prod_right
  apply Integrable.ae_eq_of_forall_setIntegral_eq (⇑a) (bridgeCutPair θ φ) ha hf
  intro S hS hSμ
  let χ : BridgeAmbient := indicatorConstLp 2 hS hSμ.ne (1:ℝ)
  let A : bridgeSpace →L[ℝ] ℝ := (innerSL ℝ χ).comp bridgeSpace.subtypeL
  have hA (w : bridgeSpace) : A w=∫ q in S, (w:BridgeAmbient) q ∂unitMeasure := by
    change ⟪χ,(w:BridgeAmbient)⟫_ℝ=_
    simpa only [RCLike.inner_apply,conj_trivial,one_mul,mul_one,χ] using
      L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ (w:BridgeAmbient) hS (1:ℝ) hSμ.ne
  have hR (s : UnitPoint) : A (bridgeRepresenter s)=∫ q in S, bridgeTest q s ∂unitMeasure := by
    rw [hA]
    apply integral_congr_ae
    exact ((bridgeTest_memLp s.property).coeFn_toLp).filter_mono
      (ae_mono Measure.restrict_le_self)
  have hφ := (Lp.memLp φ).integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hI : Integrable (fun s => φ s • bridgeRepresenter s) θ :=
    hφ.norm.mono' (hφ.aestronglyMeasurable.smul bridgeRepresenter_continuous.aestronglyMeasurable)
      (ae_of_all _ fun s => by rw [norm_smul,bridgeRepresenter_norm,mul_one])
  change (∫ q in S, (v:BridgeAmbient) q ∂unitMeasure)=_
  rw [← hA v,show v=(∫ s, φ s • bridgeRepresenter s ∂θ) from bridgeCut_adjoint_bochner θ φ,
    ← A.integral_comp_comm hI]
  have hJ : Integrable F (θ.prod (unitMeasure.restrict S)) :=
    hF.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  calc
    _ = ∫ s, (∫ q in S, φ s*bridgeTest q s ∂unitMeasure) ∂θ := by
      apply integral_congr_ae
      refine ae_of_all _ fun s => ?_
      show A (φ s • bridgeRepresenter s) = ∫ q in S, φ s*bridgeTest q s ∂unitMeasure
      rw [map_smul,smul_eq_mul,hR,integral_const_mul]
    _ = _ := integral_integral_swap hJ

/-- Its mean vanishes and its squared norm is the bridge-kernel quadratic form. -/
theorem bridgeCutPair_mass (φ : BridgeL2 θ) :
    MemLp (bridgeCutPair θ φ) 2 unitMeasure ∧
    (∫ p, bridgeCutPair θ φ p ∂unitMeasure)=0 ∧
    ⟪φ,bridgeIntegralOperator θ φ⟫_ℝ=(∫ p, (bridgeCutPair θ φ p)^2 ∂unitMeasure) := by
  let v : bridgeSpace := (bridgeSampling θ).adjoint φ
  let a : BridgeAmbient := v
  have ha : a =ᵐ[unitMeasure] bridgeCutPair θ φ := bridgeCut_adjoint_ae θ φ
  refine ⟨(Lp.memLp a).ae_eq ha,?_,?_⟩
  · change (∫ q, (∫ s, φ s*bridgeTest q s ∂θ) ∂unitMeasure)=0
    rw [← integral_integral_swap (bridgeCutPair_joint_integrable θ φ)]
    have h (s : UnitPoint) : (∫ p, φ s*bridgeTest p s ∂unitMeasure)=0 := by
      rw [integral_const_mul,(bridgeTest_feature_integrals s).1,mul_zero]
    simp_rw [h,integral_zero]
  have hQ : ⟪φ,bridgeIntegralOperator θ φ⟫_ℝ=⟪a,a⟫_ℝ := by
    rw [bridgeIntegralOperator,ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [hQ,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha] with p hp
  simp [hp,pow_two]
