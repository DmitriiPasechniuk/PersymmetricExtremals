import PersymmetricExtremals.Chains.SineContinuum.SpatialCanonicalEnergy
import PersymmetricExtremals.Chains.StringMeasure.CutFitLinearization

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory StringMeasure
open scoped InnerProductSpace ENNReal

noncomputable section

private theorem bridgeSampling_adjoint_kernel (θ : Measure UnitPoint) [IsProbabilityMeasure θ]
    (v : BridgeL2 θ) (s : UnitPoint) :
    ((bridgeSampling θ).adjoint v) s=∫ r, bridgeKernel s r*v r ∂θ := by
  rw [bridgeSpace_apply,ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [bridgeSampling_values θ (bridgeRepresenter s)] with r hr
  change ⟪bridgeSampling θ (bridgeRepresenter s) r,v r⟫_ℝ=bridgeKernel s r*v r
  rw [hr,bridgeSpace_reproducing]
  simp [RCLike.inner_apply,bridgeKernel,min_comm,mul_comm]

theorem bridgeCanonicalFit_continuous (p : UnitPoint) :
    Continuous (fun s : UnitPoint => bridgeFit canonicalBridgeMeasure (1/4) p s) := by
  simp only [bridgeSpace_apply]
  exact bridgeRepresenter_continuous.inner continuous_const

theorem bridgeCanonicalFit_bound (p s : UnitPoint) :
    ‖bridgeFit canonicalBridgeMeasure (1/4) p s‖≤‖bridgeFit canonicalBridgeMeasure (1/4) p‖ := by
  simpa only [bridgeSpace_apply,bridgeRepresenter_norm,one_mul] using
    (norm_inner_le_norm (𝕜 := ℝ) (bridgeRepresenter s) (bridgeFit canonicalBridgeMeasure (1/4) p))

/-- The inverse determines the representative at every cut, including its prescribed left value. -/
theorem spatialReferenceResidual_eq (p s : UnitPoint) :
    bridgeReferenceResidual canonicalBridgeMeasure (1/4) p s=spatialCanonicalResidual p s := by
  let θ := canonicalBridgeMeasure
  let v := bridgeResidual θ (1/4) p
  let u : bridgeSpace := (bridgeSampling θ).adjoint v
  have hu : ⟪bridgeRepresenter s,u⟫_ℝ=∫ r, bridgeKernel s r*v r ∂θ :=
    bridgeSampling_adjoint_kernel θ v s
  have ha : v =ᵐ[θ] fun s : UnitPoint => spatialCanonicalResidual p s := spatialCanonicalResidual_ae p
  have hI : (∫ r, bridgeKernel s r*v r ∂θ)=
      ∫ r : UnitPoint, bridgeKernel s r*spatialCanonicalResidual p r ∂θ :=
    integral_congr_ae (ha.mono fun r hr => congrArg (fun x => bridgeKernel s r*x) hr)
  unfold bridgeReferenceResidual
  rw [bridgeSpace_apply]
  change bridgeTest p s-⟪bridgeRepresenter s,(1/4:ℝ) • u⟫_ℝ=spatialCanonicalResidual p s
  rw [real_inner_smul_right (bridgeRepresenter s) u (1/4),hu,hI]
  linarith only [spatialCanonicalResidual_kernel_equation p s]

instance canonicalBridgeMeasure_nullSingleton : NullSingletonClass canonicalBridgeMeasure := by
  constructor
  intro p
  let e : UnitPoint → ℝ := Subtype.val
  have he := MeasurableEmbedding.subtype_coe (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
  change volume.comap e {p}=0
  rw [Measure.comap_apply e he.injective (fun _ hs => he.measurableSet_image.2 hs)
    volume (measurableSet_singleton p),image_singleton,measure_singleton]

theorem canonicalBridgeMeasure_ae_not_atom (θ : Measure UnitPoint) [IsFiniteMeasure θ] :
    ∀ᵐ p ∂canonicalBridgeMeasure, θ {p}=0 := by
  have h := Measure.countable_meas_level_set_pos (μ := θ) measurable_id
  have hc : {p : UnitPoint | 0<θ {p}}.Countable := by
    simpa only [id_eq,Set.ofPred_eq_eq_singleton] using h
  exact (hc.ae_notMem canonicalBridgeMeasure).mono fun p hp =>
    nonpos_iff_eq_zero.mp (le_of_not_gt hp)

theorem spatialReferenceResidual_measurable :
    Measurable (fun x : UnitPoint×UnitPoint => bridgeReferenceResidual canonicalBridgeMeasure (1/4) x.1 x.2) := by
  simp only [spatialReferenceResidual_eq]
  have hF : Continuous (fun p : UnitPoint => hypergeometricF p) :=
    continuousOn_iff_continuous_domRestrict.mp (spatialRegular_continuousOn.mono Ioo_subset_Ico_self)
  have hA : Continuous (fun p : UnitPoint => spatialDirichletLeft p) :=
    continuousOn_iff_continuous_domRestrict.mp (fun p hp =>
      (spatialDirichletLeft_continuousAt (by
        rw [Real.norm_eq_abs,abs_of_pos hp.1]
        exact hp.2)).continuousWithinAt)
  let R (p : UnitPoint) : UnitPoint := ⟨1-p,reflect_mem p.property⟩
  have hR : Continuous R :=
    (continuous_const.sub continuous_subtype_val).subtype_mk (fun p => reflect_mem p.property)
  have hW : Continuous spatialWeight := by unfold spatialWeight; fun_prop
  have hL : Measurable (fun x : UnitPoint×UnitPoint =>
      π*hypergeometricF (1-x.1)*spatialDirichletLeft x.2) :=
    (measurable_const.mul (((hF.comp hR).comp continuous_fst).measurable)).mul
      ((hA.comp continuous_snd).measurable)
  have hR' : Measurable (fun x : UnitPoint×UnitPoint =>
      -π*hypergeometricF x.1*spatialDirichletLeft (1-x.2)) :=
    (measurable_const.mul ((hF.comp continuous_fst).measurable)).mul
      (((hA.comp hR).comp continuous_snd).measurable)
  unfold spatialCanonicalResidual spatialWeightedResidual
  exact (hL.ite (measurableSet_le (measurable_subtype_coe.comp measurable_snd)
    (measurable_subtype_coe.comp measurable_fst)) hR').div
    ((hW.comp continuous_subtype_val |>.comp continuous_snd).measurable)

/-- The density used by `measureEnergy`, transported to the open-interval subtype. -/
theorem canonicalBridgeDensity_rnDeriv (θ : Measure UnitPoint) [IsProbabilityMeasure θ] :
    (fun p : UnitPoint => (θ.map Subtype.val).rnDeriv volume p) =ᵐ[canonicalBridgeMeasure]
      θ.rnDeriv canonicalBridgeMeasure := by
  let e : UnitPoint → ℝ := Subtype.val
  have he := MeasurableEmbedding.subtype_coe (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
  have hchain := Measure.rnDeriv_mul_rnDeriv' (μ := θ.map e) (ν := unitMeasure) (κ := volume)
    (Measure.restrict_le_self.absolutelyContinuous : unitMeasure ≪ volume)
  rw [← canonicalBridgeMeasure_map] at hchain
  have hchain' := he.ae_map_iff.1 hchain
  have hmap := he.rnDeriv_map θ canonicalBridgeMeasure
  filter_upwards [hchain',hmap,canonicalBridgeDensity_ae] with p h₁ h₂ h₃
  change (θ.map e).rnDeriv (canonicalBridgeMeasure.map e) (e p)*
    (canonicalBridgeMeasure.map e).rnDeriv volume (e p)=(θ.map e).rnDeriv volume (e p) at h₁
  rw [h₂,h₃,mul_one] at h₁
  exact h₁.symm

end
end PersymmetricExtremals.Chains.SineContinuum
