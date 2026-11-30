import PersymmetricExtremals.Chains.SineContinuum.SpatialHellingerMoments
import PersymmetricExtremals.Chains.SineContinuum.SpatialLinearizationProfiles
import PersymmetricExtremals.Chains.StringMeasure.BridgeCutMeasurable
import PersymmetricExtremals.Chains.StringMeasure.BridgeHellingerOperator

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory StringMeasure
open scoped ENNReal InnerProductSpace

noncomputable section

private def spatialEnergyIntegrand (θ : Measure UnitPoint) [IsProbabilityMeasure θ] (p : UnitPoint) : ℝ :=
  (bridgeWeight p*(bridgeDiagonal θ (1/4) p)^2)/bridgeRootDensity θ canonicalBridgeMeasure p

private def spatialEnergyENN (θ : Measure UnitPoint) [IsProbabilityMeasure θ] (p : UnitPoint) : ℝ≥0∞ :=
  ENNReal.ofReal (bridgeWeight p*(bridgeDiagonal θ (1/4) p)^2)/
    ENNReal.ofReal (bridgeRootDensity θ canonicalBridgeMeasure p)

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

private theorem spatialEnergyENN_measurable : Measurable (spatialEnergyENN θ) := by
  have hw : Continuous bridgeWeight := by unfold bridgeWeight; fun_prop
  exact ((hw.measurable.comp measurable_subtype_coe).mul
    ((bridgeDiagonal_measurable θ (1/4)).pow_const 2)).ennreal_ofReal.div
      (bridgeRootDensity_measurable θ canonicalBridgeMeasure).ennreal_ofReal

private theorem spatialEnergy_lintegral : measureEnergy θ (1/4)=
    ∫⁻ p, spatialEnergyENN θ p ∂canonicalBridgeMeasure := by
  unfold measureEnergy spatialEnergyENN bridgeRootDensity
  apply lintegral_congr_ae
  filter_upwards [canonicalBridgeDensity_rnDeriv θ] with p hp
  rw [hp]

private theorem spatialEnergyIntegrand_nonneg (p : UnitPoint) : 0≤spatialEnergyIntegrand θ p :=
  div_nonneg (mul_nonneg (bridgeWeight_pos p.property).le (sq_nonneg _)) (sqrt_nonneg _)

private theorem spatialEnergyENN_toReal (p : UnitPoint) :
    (spatialEnergyENN θ p).toReal=spatialEnergyIntegrand θ p := by
  have hρ : 0≤bridgeRootDensity θ canonicalBridgeMeasure p := sqrt_nonneg _
  unfold spatialEnergyENN spatialEnergyIntegrand
  rw [ENNReal.toReal_div,ENNReal.toReal_ofReal (mul_nonneg (bridgeWeight_pos p.property).le (sq_nonneg _)),
    ENNReal.toReal_ofReal hρ]

private theorem spatialEnergy_real_integral (hfin : measureEnergy θ (1/4)≠∞) :
    (∀ᵐ p ∂canonicalBridgeMeasure, 0<bridgeRootDensity θ canonicalBridgeMeasure p) ∧
    Integrable (spatialEnergyIntegrand θ) canonicalBridgeMeasure ∧
    (∫ p, spatialEnergyIntegrand θ p ∂canonicalBridgeMeasure)=(measureEnergy θ (1/4)).toReal := by
  have h := spatialEnergy_lintegral θ
  have hf : (∫⁻ p, spatialEnergyENN θ p ∂canonicalBridgeMeasure)≠∞ := h ▸ hfin
  have hM : AEMeasurable (spatialEnergyENN θ) canonicalBridgeMeasure := (spatialEnergyENN_measurable θ).aemeasurable
  have ha := ae_lt_top' hM hf
  have hPos : ∀ᵐ p ∂canonicalBridgeMeasure, 0<bridgeRootDensity θ canonicalBridgeMeasure p := by
    filter_upwards [ha] with p hp
    have hρ : 0≤bridgeRootDensity θ canonicalBridgeMeasure p := sqrt_nonneg _
    rcases hρ.eq_or_lt with hzero|hpos
    · have hS : 0<bridgeDiagonal θ (1/4) p := zero_lt_one.trans_le
        (bridgeDiagonal_ge_one θ (by norm_num : (0:ℝ)≤1/4) p)
      have hn : 0<bridgeWeight p*(bridgeDiagonal θ (1/4) p)^2 :=
        mul_pos (bridgeWeight_pos p.property) (sq_pos_of_pos hS)
      unfold spatialEnergyENN at hp
      rw [← hzero,ENNReal.ofReal_zero,ENNReal.div_zero (ENNReal.ofReal_pos.mpr hn).ne'] at hp
      exact (lt_irrefl _ hp).elim
    · exact hpos
  have hI : Integrable (spatialEnergyIntegrand θ) canonicalBridgeMeasure :=
    (integrable_toReal_of_lintegral_ne_top hM hf).congr (ae_of_all _ (spatialEnergyENN_toReal θ))
  have hEq : ENNReal.ofReal (∫ p, spatialEnergyIntegrand θ p ∂canonicalBridgeMeasure)=measureEnergy θ (1/4) := by
    rw [h,ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (spatialEnergyIntegrand_nonneg θ))]
    apply lintegral_congr_ae
    filter_upwards [ha] with p hp
    rw [← spatialEnergyENN_toReal θ p,ENNReal.ofReal_toReal hp.ne]
  refine ⟨hPos,hI,?_⟩
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (spatialEnergyIntegrand_nonneg θ))]
    using congrArg ENNReal.toReal hEq

theorem spatialCanonicalEnergy_real_eq_Z :
    (measureEnergy canonicalBridgeMeasure (1/4)).toReal=∫ p, spatialZ p ∂canonicalBridgeMeasure := by
  have hf : measureEnergy canonicalBridgeMeasure (1/4)≠∞ := by
    rw [spatialCanonicalEnergy_cSin]
    exact ENNReal.ofReal_ne_top
  rw [← (spatialEnergy_real_integral canonicalBridgeMeasure hf).2.2]
  apply integral_congr_ae
  filter_upwards [Measure.rnDeriv_self canonicalBridgeMeasure] with p hp
  unfold spatialEnergyIntegrand bridgeRootDensity spatialZ
  rw [hp,ENNReal.toReal_one,sqrt_one,div_one]

private theorem spatialEnergy_pointwise {p : UnitPoint}
    (hp : 0<bridgeRootDensity θ canonicalBridgeMeasure p) :
    2*(spatialZOne p*bridgeDiagonal θ (1/4) p)-spatialZ p*bridgeRootDensity θ canonicalBridgeMeasure p≤
      spatialEnergyIntegrand θ p := by
  let ρ := bridgeRootDensity θ canonicalBridgeMeasure p
  let S := bridgeDiagonal θ (1/4) p
  let S₀ := bridgeDiagonal canonicalBridgeMeasure (1/4) p
  let w := bridgeWeight p
  have hw : 0<w := bridgeWeight_pos p.property
  have hρ : 0<ρ := hp
  have h := mul_nonneg (div_nonneg hw.le hρ.le) (sq_nonneg (S-S₀*ρ))
  rw [spatialZOne_actual,spatialZ,spatialEnergyIntegrand]
  change 2*(w*S₀*S)-w*S₀^2*ρ≤w*S^2/ρ
  have he : w/ρ*(S-S₀*ρ)^2 = w*S^2/ρ-(2*(w*S₀*S)-w*S₀^2*ρ) := by
    field_simp [hρ.ne']
    ring
  rw [he] at h
  exact sub_nonneg.mp h

def spatialMixedVariation (p : UnitPoint) : ℝ :=
  spatialZOne p*(bridgeDiagonal θ (1/4) p-bridgeDiagonal canonicalBridgeMeasure (1/4) p)

private theorem spatialMixedVariation_eq (p : UnitPoint) :
    spatialMixedVariation θ p=spatialZOne p*bridgeDiagonal θ (1/4) p-spatialZ p := by
  unfold spatialMixedVariation
  rw [spatialZOne_actual,spatialZ]
  ring

/-- The mixed variation is integrable, and Fubini gives its Hellinger lower bound. -/
theorem spatialMixed_fubini :
    Integrable (spatialMixedVariation θ) canonicalBridgeMeasure ∧
    (1/4)*((∫ s, spatialQuadraticProfile s ∂θ)-(∫ s, spatialQuadraticProfile s ∂canonicalBridgeMeasure))-
      (1/4)^2*bridgeHellingerConstant θ canonicalBridgeMeasure*
        (∫ s, spatialQuadraticProfile s ∂(bridgeHellinger θ canonicalBridgeMeasure))≤
      ∫ p, spatialMixedVariation θ p ∂canonicalBridgeMeasure := by
  let ν := canonicalBridgeMeasure
  let H := bridgeHellinger θ ν
  let C := bridgeHellingerConstant θ ν
  let t := bridgeReferenceResidual ν (1/4)
  let A (μ : Measure UnitPoint) (p : UnitPoint) := spatialZOne p*(∫ s, (t p s)^2 ∂μ)
  have hA (μ : Measure UnitPoint) [IsFiniteMeasure μ] : Integrable (A μ) ν :=
    spatialQuadraticProfile_fubini_integrable μ
  have hF (μ : Measure UnitPoint) [IsFiniteMeasure μ] :
      (∫ p, A μ p ∂ν)=(∫ s, spatialQuadraticProfile s ∂μ) := spatialQuadraticProfile_fubini μ
  have hL : Integrable (fun p => (1/4)*(A θ p-A ν p)-(1/4)^2*C*A H p) ν :=
    (((hA θ).sub (hA ν)).const_mul _).sub ((hA H).const_mul _)
  have hPoint (p : UnitPoint) : (1/4)*(A θ p-A ν p)-(1/4)^2*C*A H p≤spatialMixedVariation θ p := by
    have h := bridgeDiagonal_hellinger_lower θ ν (by norm_num : (0:ℝ)<1/4) p
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h (spatialZOne_nonneg p.property))
    dsimp only [A,t,C,H]
    ring
  have hP : Integrable (fun p => (1/4)*(A θ p-A ν p)) ν := ((hA θ).sub (hA ν)).const_mul _
  have hQ : Integrable (fun p => (1/4)^2*C*A H p) ν := (hA H).const_mul _
  have hUpper (p : UnitPoint) : spatialMixedVariation θ p≤(1/4)*(A θ p-A ν p) := by
    have h := bridgeDiagonal_linearization θ ν (by norm_num : (0:ℝ)<1/4) p
    have hQ := (bridgeCovarianceInverse_quadratic_bounds θ (by norm_num : (0:ℝ)≤1/4)
      (bridgeLinearResponse θ ν (1/4) p)).1
    apply (mul_le_mul_of_nonneg_left (h.le.trans (sub_le_self _ (mul_nonneg (sq_nonneg _) hQ)))
      (spatialZOne_nonneg p.property)).trans_eq
    dsimp only [A,t]
    ring
  have hInt : Integrable (spatialMixedVariation θ) ν := by
    have hm : AEStronglyMeasurable (spatialMixedVariation θ) ν :=
      (spatialZOne_continuous.measurable.mul
        ((bridgeDiagonal_measurable θ (1/4)).sub (bridgeDiagonal_measurable ν (1/4)))).aestronglyMeasurable
    refine (hL.norm.add hP.norm).mono' hm (ae_of_all _ fun p => ?_)
    simp only [Real.norm_eq_abs,Pi.add_apply]
    have hlo := hPoint p
    have hhi := hUpper p
    have hloAbs := neg_abs_le ((1/4)*(A θ p-A ν p)-(1/4)^2*C*A H p)
    have hhiAbs := le_abs_self ((1/4)*(A θ p-A ν p))
    have hloNonneg := abs_nonneg ((1/4)*(A θ p-A ν p)-(1/4)^2*C*A H p)
    have hhiNonneg := abs_nonneg ((1/4)*(A θ p-A ν p))
    exact abs_le.mpr ⟨by linarith only [hlo,hloAbs,hhiNonneg],by linarith only [hhi,hhiAbs,hloNonneg]⟩
  refine ⟨hInt,?_⟩
  have hI := integral_mono hL hInt hPoint
  have hSplit : (∫ p, (1/4)*(A θ p-A ν p)-(1/4)^2*C*A H p ∂ν)=
      (1/4)*((∫ s, spatialQuadraticProfile s ∂θ)-(∫ s, spatialQuadraticProfile s ∂ν))-
        (1/4)^2*C*(∫ s, spatialQuadraticProfile s ∂H) := by
    calc
      _ = (∫ p, (1/4)*(A θ p-A ν p) ∂ν)-(∫ p, (1/4)^2*C*A H p ∂ν) := integral_sub hP hQ
      _ = _ := by rw [integral_const_mul,integral_const_mul,integral_sub (hA θ) (hA ν),hF θ,hF ν,hF H]
  rw [hSplit] at hI
  exact hI

theorem spatialEnergy_first_linearization (hfin : measureEnergy θ (1/4)≠∞) :
    (∫ p, spatialZ p*(1-bridgeRootDensity θ canonicalBridgeMeasure p) ∂canonicalBridgeMeasure)+
      2*(∫ p, spatialMixedVariation θ p ∂canonicalBridgeMeasure)≤
      (measureEnergy θ (1/4)).toReal-(measureEnergy canonicalBridgeMeasure (1/4)).toReal := by
  let ν := canonicalBridgeMeasure
  let ρ := bridgeRootDensity θ ν
  let M (p : UnitPoint) := spatialZOne p*bridgeDiagonal θ (1/4) p
  have hE := spatialEnergy_real_integral θ hfin
  have hZ := spatialZ_integrable ν
  have hM : Integrable M ν := by
    have h : (fun p => spatialMixedVariation θ p+spatialZ p)=M := by
      funext p
      rw [spatialMixedVariation_eq,sub_add_cancel]
    rw [← h]
    exact (spatialMixed_fubini θ).1.add hZ
  have hP : Integrable (fun p => spatialZ p*ρ p) ν := spatialZ_mul_integrable (bridgeRootDensity_integrable θ ν)
  have hA : Integrable (fun p => 2*M p-spatialZ p*ρ p) ν := (hM.const_mul _).sub hP
  have hI := integral_mono_ae hA hE.2.1 (hE.1.mono fun _ hp => spatialEnergy_pointwise θ hp)
  rw [integral_sub (hM.const_mul 2) hP,integral_const_mul,hE.2.2] at hI
  have hF : (∫ p, spatialMixedVariation θ p ∂ν)=(∫ p, M p ∂ν)-(∫ p, spatialZ p ∂ν) := by
    simp_rw [spatialMixedVariation_eq θ]
    exact integral_sub hM hZ
  have hBase : (∫ p, spatialZ p*(1-ρ p) ∂ν)=(∫ p, spatialZ p ∂ν)-(∫ p, spatialZ p*ρ p ∂ν) := by
    simp_rw [mul_sub,mul_one]
    exact integral_sub hZ hP
  change (∫ p, spatialZ p*(1-ρ p) ∂ν)+2*(∫ p, spatialMixedVariation θ p ∂ν)≤_
  rw [hBase,hF,spatialCanonicalEnergy_real_eq_Z]
  linarith only [hI]

/-- The first integrated square inequality in the order on extended energies. -/
theorem spatialEnergy_first_linearization_extended :
    ENNReal.ofReal ((measureEnergy canonicalBridgeMeasure (1/4)).toReal+
      (∫ p, spatialZ p*(1-bridgeRootDensity θ canonicalBridgeMeasure p) ∂canonicalBridgeMeasure)+
      2*(∫ p, spatialMixedVariation θ p ∂canonicalBridgeMeasure))≤measureEnergy θ (1/4) := by
  by_cases hInf : measureEnergy θ (1/4)=∞
  · rw [hInf]
    exact le_top
  have h := spatialEnergy_first_linearization θ hInf
  apply le_trans ?_ (le_of_eq (ENNReal.ofReal_toReal hInf))
  exact ENNReal.ofReal_le_ofReal (by linarith only [h])

/-- The full linearization inequality with the equivalent operator-norm expression for its coefficient. -/
theorem spatialEnergy_linearization_norm :
    ENNReal.ofReal ((measureEnergy canonicalBridgeMeasure (1/4)).toReal-
      ((∫ s, spatialNormal s ∂θ)-(∫ s, spatialNormal s ∂canonicalBridgeMeasure))+
      (∫ s, spatialZ s/2-bridgeHellingerConstant θ canonicalBridgeMeasure/8*spatialQuadraticProfile s
        ∂(bridgeHellinger θ canonicalBridgeMeasure)))≤measureEnergy θ (1/4) := by
  by_cases hInf : measureEnergy θ (1/4)=∞
  · rw [hInf]
    exact le_top
  let ν := canonicalBridgeMeasure
  let H := bridgeHellinger θ ν
  let C := bridgeHellingerConstant θ ν
  have hF := spatialEnergy_first_linearization θ hInf
  rw [spatialHellinger_Z_moment θ] at hF
  have hM := (spatialMixed_fubini θ).2
  have hN (μ : Measure UnitPoint) [IsFiniteMeasure μ] :
      (∫ s, spatialNormal s ∂μ)=(∫ s, spatialZ s ∂μ)/2-(∫ s, spatialQuadraticProfile s ∂μ)/2 := by
    unfold spatialNormal
    rw [integral_sub ((spatialZ_integrable μ).div_const 2) ((spatialQuadraticProfile_integrable μ).div_const 2),
      integral_div,integral_div]
  have hHC : (∫ s, spatialZ s/2-C/8*spatialQuadraticProfile s ∂H)=
      (∫ s, spatialZ s ∂H)/2-C/8*(∫ s, spatialQuadraticProfile s ∂H) := by
    rw [integral_sub ((spatialZ_integrable H).div_const 2) ((spatialQuadraticProfile_integrable H).const_mul _),
      integral_div,integral_const_mul]
  apply le_trans ?_ (le_of_eq (ENNReal.ofReal_toReal hInf))
  apply ENNReal.ofReal_le_ofReal
  change (measureEnergy ν (1/4)).toReal-((∫ s, spatialNormal s ∂θ)-(∫ s, spatialNormal s ∂ν))+
    (∫ s, spatialZ s/2-C/8*spatialQuadraticProfile s ∂H)≤_
  rw [hN θ,hN ν,hHC]
  dsimp only [ν,H,C] at *
  linarith only [hF,hM]

end
end PersymmetricExtremals.Chains.SineContinuum
