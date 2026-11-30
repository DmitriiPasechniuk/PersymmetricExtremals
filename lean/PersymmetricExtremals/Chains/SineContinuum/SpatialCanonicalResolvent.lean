import PersymmetricExtremals.Chains.SineContinuum.SpatialGreenResidual
import PersymmetricExtremals.Chains.StringMeasure.CutFunctional

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory StringMeasure
open scoped Interval InnerProductSpace

noncomputable section

/-- The canonical measure `dp` on the open interval, in the space used by the cut functional. -/
def canonicalBridgeMeasure : Measure UnitPoint :=
  volume.comap (Subtype.val : UnitPoint → ℝ)

@[simp]
theorem canonicalBridgeMeasure_map : canonicalBridgeMeasure.map Subtype.val = unitMeasure := by
  rw [canonicalBridgeMeasure,map_comap_subtype_coe measurableSet_Ioo,unitMeasure]

instance canonicalBridgeMeasure_probability : IsProbabilityMeasure canonicalBridgeMeasure := by
  constructor
  have h := congrArg (fun μ : Measure ℝ => μ univ) canonicalBridgeMeasure_map
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ] at h
  exact h.trans (measure_univ : unitMeasure univ = 1)

theorem canonicalBridgeMeasure_integral (f : ℝ → ℝ) :
    (∫ x : UnitPoint, f x ∂canonicalBridgeMeasure) = ∫ x, f x ∂unitMeasure := by
  rw [← canonicalBridgeMeasure_map, (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integral_map]

/-- The representative of `t_p` established by the canonical resolvent equation below. -/
def spatialCanonicalResidual (p s : ℝ) : ℝ := spatialWeightedResidual p s / spatialWeight s

private theorem spatialCanonicalResidual_formula {p s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    spatialCanonicalResidual p s =
      if s≤p then π*hypergeometricF (1-p)*spatialWeight s*regularSolution.firstDerivative (min s p)
      else -π*hypergeometricF p*spatialWeight s*regularSolution.firstDerivative (1-max s p) := by
  have hw : 0 < spatialWeight s := bridgeWeight_pos hs
  have hW : spatialWeight s^2 = s*(1-s) := sq_sqrt (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))
  by_cases h : s≤p
  · simp only [spatialCanonicalResidual,spatialWeightedResidual,ite_eq_left h,min_eq_left h,
      spatialDirichletLeft,← hW]
    field_simp [hw.ne']
  · simp only [spatialCanonicalResidual,spatialWeightedResidual,ite_eq_right h,max_eq_left (le_of_not_ge h),
      spatialDirichletLeft,sub_sub_cancel, mul_comm (1-s) s,← hW]
    field_simp [hw.ne']

private theorem spatialCanonicalResidual_memLp (p : UnitPoint) :
    MemLp (fun s : UnitPoint => spatialCanonicalResidual p s) 2 canonicalBridgeMeasure := by
  let L (s : ℝ) := π*hypergeometricF (1-p)*spatialWeight s*regularSolution.firstDerivative (min s p)
  let R (s : ℝ) := -π*hypergeometricF p*spatialWeight s*regularSolution.firstDerivative (1-max s p)
  have hW : Continuous spatialWeight := by unfold spatialWeight; fun_prop
  have hL : ContinuousOn L (Icc (0:ℝ) 1) :=
    (hW.continuousOn.const_mul _).mul (spatialRegularFirst_continuousOn.comp
      (continuous_id.min continuous_const).continuousOn (spatialRegular_min_mapsTo p.property))
  have hR : ContinuousOn R (Icc (0:ℝ) 1) :=
    (hW.continuousOn.const_mul _).mul (spatialRegularFirst_continuousOn.comp
      (continuous_const.sub (continuous_id.max continuous_const)).continuousOn
      (spatialRegular_reflectedMax_mapsTo p.property))
  have hCL : Continuous (fun s : UnitPoint => L s) :=
    continuousOn_iff_continuous_domRestrict.mp (hL.mono Ioo_subset_Icc_self)
  have hCR : Continuous (fun s : UnitPoint => R s) :=
    continuousOn_iff_continuous_domRestrict.mp (hR.mono Ioo_subset_Icc_self)
  have heq : (fun s : UnitPoint => spatialCanonicalResidual p s) =
      fun s : UnitPoint => if (s:ℝ)≤p then L s else R s :=
    funext fun s => spatialCanonicalResidual_formula s.property
  rw [heq]
  have hm : Measurable (fun s : UnitPoint => if (s:ℝ)≤p then L s else R s) := hCL.measurable.ite
    (measurableSet_le measurable_subtype_coe measurable_const) hCR.measurable
  obtain ⟨cL,hcL⟩ := (isCompact_Icc.image_of_continuousOn hL.norm).bddAbove
  obtain ⟨cR,hcR⟩ := (isCompact_Icc.image_of_continuousOn hR.norm).bddAbove
  refine MemLp.of_bound hm.aestronglyMeasurable (max cL cR) (ae_of_all _ fun s => ?_)
  split
  · exact (hcL ⟨s,Ioo_subset_Icc_self s.property,rfl⟩).trans (le_max_left _ _)
  · exact (hcR ⟨s,Ioo_subset_Icc_self s.property,rfl⟩).trans (le_max_right _ _)

theorem spatialCanonicalResidual_kernel_equation (p s : UnitPoint) :
    spatialCanonicalResidual p s+(1/4)*(∫ r : UnitPoint,
      bridgeKernel s r*spatialCanonicalResidual p r ∂canonicalBridgeMeasure) = bridgeTest p s := by
  have hw : 0 < spatialWeight s := bridgeWeight_pos s.property
  have h : (spatialWeight s/4)*(∫ r : UnitPoint,
      bridgeKernel s r*spatialCanonicalResidual p r ∂canonicalBridgeMeasure) =
      ∫ r in Ioo (0:ℝ) 1, (min (s:ℝ) r-(s:ℝ)*r)*(spatialWeightedResidual p r/(4*r*(1-r))) := by
    rw [← integral_const_mul,canonicalBridgeMeasure_integral
      (fun r => spatialWeight s/4*(bridgeKernel s r*spatialCanonicalResidual p r))]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    have hwr : 0 < spatialWeight r := bridgeWeight_pos hr
    have hW : spatialWeight r^2 = r*(1-r) := sq_sqrt (mul_nonneg hr.1.le (sub_nonneg.mpr hr.2.le))
    change spatialWeight s/4*((min (s:ℝ) r-(s:ℝ)*r)/(spatialWeight s*spatialWeight r)*
      (spatialWeightedResidual p r/spatialWeight r)) =
        (min (s:ℝ) r-(s:ℝ)*r)*(spatialWeightedResidual p r/(4*r*(1-r)))
    rw [show 4*r*(1-r)=4*(r*(1-r)) by ring,← hW]
    field_simp [hw.ne',hwr.ne']
  apply mul_left_cancel₀ hw.ne'
  rw [mul_add,show spatialWeight s*spatialCanonicalResidual p s = spatialWeightedResidual p s by
    unfold spatialCanonicalResidual
    field_simp [hw.ne'], ← mul_assoc,show spatialWeight s*(1/4)=spatialWeight s/4 by ring,h,
    spatialWeightedResidual_convolution p.property s.property]
  unfold bridgeTest
  change (s:ℝ)-(if (p:ℝ)<s then 1 else 0) =
    spatialWeight s*(((s:ℝ)-(if (p:ℝ)<s then 1 else 0))/spatialWeight s)
  field_simp [hw.ne']

/-- Exact equality with the inverse in the article's canonical cut functional. -/
theorem spatialCanonicalResidual_ae (p : UnitPoint) :
    bridgeInverse canonicalBridgeMeasure (1/4) (bridgeCut canonicalBridgeMeasure p) =ᵐ[canonicalBridgeMeasure]
      fun s : UnitPoint => spatialCanonicalResidual p s := by
  let θ := canonicalBridgeMeasure
  let v := (spatialCanonicalResidual_memLp p).toLp (fun s : UnitPoint => spatialCanonicalResidual p s)
  have hv : v =ᵐ[θ] fun s : UnitPoint => spatialCanonicalResidual p s :=
    (spatialCanonicalResidual_memLp p).coeFn_toLp
  let k := bridgeIntegralOperator θ v
  have hk : k =ᵐ[θ] fun s : UnitPoint => ∫ r : UnitPoint,
      bridgeKernel s r*spatialCanonicalResidual p r ∂θ :=
    (bridgeIntegralOperator_ae θ v).mono fun s hs => hs.trans
      (integral_congr_ae (hv.mono fun r hr => congrArg (fun v => bridgeKernel s r*v) hr))
  have he : bridgeShift θ (1/4) v = bridgeCut θ p := by
    apply Lp.ext
    change (v+(1/4:ℝ) • k : BridgeL2 θ) =ᵐ[θ] bridgeCut θ p
    filter_upwards [Lp.coeFn_add v ((1/4:ℝ) • k),Lp.coeFn_smul (1/4:ℝ) k,hv,hk,
      (bridgeCut_memLp θ p).coeFn_toLp] with s hadd hsmul hvs hks hcut
    change (v+(1/4:ℝ) • k : BridgeL2 θ) s =
      ((bridgeCut_memLp θ p).toLp (fun r : UnitPoint => bridgeTest p r)) s
    rw [hadd]
    change v s+((1/4:ℝ) • k : BridgeL2 θ) s = _
    rw [hsmul]
    change v s+(1/4)*k s = _
    rw [hvs,hks,hcut]
    exact spatialCanonicalResidual_kernel_equation p s
  have hInv := Ring.inverse_mul_cancel (bridgeShift θ (1/4))
    (bridgeShift_isUnit θ (by norm_num : (0:ℝ)≤1/4))
  have hInv := congrArg (fun T : BridgeL2 θ →L[ℝ] BridgeL2 θ => T v) hInv
  change bridgeInverse θ (1/4) (bridgeShift θ (1/4) v)=v at hInv
  rw [he] at hInv
  exact hInv ▸ hv

theorem spatialCanonicalCut_pairing (p : UnitPoint) :
    ⟪bridgeCut canonicalBridgeMeasure p,
      bridgeInverse canonicalBridgeMeasure (1/4) (bridgeCut canonicalBridgeMeasure p)⟫_ℝ =
      π*hypergeometricF p*hypergeometricF (1-p)-4 := by
  calc
    _ = ∫ s : UnitPoint, bridgeTest p s*spatialCanonicalResidual p s ∂canonicalBridgeMeasure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(bridgeCut_memLp canonicalBridgeMeasure p).coeFn_toLp,
        spatialCanonicalResidual_ae p] with s hu hv
      change bridgeCut canonicalBridgeMeasure p s=bridgeTest p s at hu
      rw [hu,hv]
      simp [RCLike.inner_apply,mul_comm]
    _ = ∫ s in Ioo (0:ℝ) 1, bridgeTest p s*spatialCanonicalResidual p s :=
      canonicalBridgeMeasure_integral (fun s => bridgeTest p s*spatialCanonicalResidual p s)
    _ = 4*(∫ s in Ioo (0:ℝ) 1,
        (s-(if (p:ℝ)<s then 1 else 0))*(spatialWeightedResidual p s/(4*s*(1-s)))) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      have hw : 0<spatialWeight s := bridgeWeight_pos hs
      have hW : spatialWeight s^2 = s*(1-s) := sq_sqrt (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))
      change ((s-(if (p:ℝ)<s then 1 else 0))/spatialWeight s)*
        (spatialWeightedResidual p s/spatialWeight s) =
        4*((s-(if (p:ℝ)<s then 1 else 0))*(spatialWeightedResidual p s/(4*s*(1-s))))
      rw [show 4*s*(1-s)=4*(s*(1-s)) by ring,← hW]
      field_simp [hw.ne']
    _ = _ := by rw [spatialWeightedResidual_cut_integral p.property]; ring

/-- The diagonal for the cut functional with the canonical measure. -/
theorem spatialCanonicalDiagonal (p : UnitPoint) :
    bridgeDiagonal canonicalBridgeMeasure (1/4) p = (π/4)*hypergeometricF p*hypergeometricF (1-p) := by
  rw [bridgeDiagonal,spatialCanonicalCut_pairing]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
