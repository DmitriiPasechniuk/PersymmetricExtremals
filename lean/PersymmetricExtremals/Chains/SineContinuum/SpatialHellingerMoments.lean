import PersymmetricExtremals.Chains.SineContinuum.SpatialZBounds
import PersymmetricExtremals.Chains.StringMeasure.BridgeHellinger

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory StringMeasure
open scoped ENNReal

noncomputable section

theorem spatialZ_mul_integrable {μ : Measure UnitPoint} {f : UnitPoint → ℝ}
    (hf : Integrable f μ) : Integrable (fun p => spatialZ p*f p) μ := by
  obtain ⟨C,hC⟩ := spatialZ_bound
  refine (hf.norm.const_mul C).mono'
    (spatialZ_measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC p) (norm_nonneg _)

/-- Cancellation of the singular terms in the scalar part of (4.2). -/
theorem spatialHellinger_Z_moment (θ : Measure UnitPoint) [IsProbabilityMeasure θ] :
    (∫ p, spatialZ p*(1-bridgeRootDensity θ canonicalBridgeMeasure p) ∂canonicalBridgeMeasure)=
      -(1/2)*((∫ p, spatialZ p ∂θ)-∫ p, spatialZ p ∂canonicalBridgeMeasure)+
        (1/2)*∫ p, spatialZ p ∂(bridgeHellinger θ canonicalBridgeMeasure) := by
  let ν := canonicalBridgeMeasure
  let σ := θ.singularPart ν
  let ρ := bridgeRootDensity θ ν
  let α (p : UnitPoint) := (θ.rnDeriv ν p).toReal
  let d (p : UnitPoint) := (ρ p-1)^2
  let f := spatialZ
  let h_d (p : UnitPoint) := ENNReal.ofReal (d p)
  have hDf : d = fun p => α p+1-2*ρ p := by
    funext p
    dsimp only [d,ρ,α]
    nlinarith only [bridgeRootDensity_sq θ ν p]
  have hα : Integrable α ν := Measure.integrable_toReal_rnDeriv
  have hρ : Integrable ρ ν := bridgeRootDensity_integrable θ ν
  have hZ : Integrable f ν := spatialZ_integrable ν
  have hA : Integrable (fun p => f p*α p) ν := spatialZ_mul_integrable hα
  have hP : Integrable (fun p => f p*ρ p) ν := spatialZ_mul_integrable hρ
  have hDmeas : Measurable h_d :=
    (((bridgeRootDensity_measurable θ ν).sub measurable_const).pow_const 2).ennreal_ofReal
  have hDfin : IsFiniteMeasure (ν.withDensity h_d) := by
    apply isFiniteMeasure_of_le (bridgeHellinger θ ν)
    rw [bridgeHellinger_decomposition]
    exact Measure.le_add_right le_rfl
  let _ : IsFiniteMeasure (ν.withDensity h_d) := hDfin
  have hθdec : θ=σ+ν.withDensity (θ.rnDeriv ν) := θ.haveLebesgueDecomposition_add ν
  have hθmom : (∫ p, f p ∂θ)=(∫ p, f p*α p ∂ν)+∫ p, f p ∂σ := by
    calc
      _ = (∫ p, f p ∂σ)+∫ p, f p ∂(ν.withDensity (θ.rnDeriv ν)) := by
        conv_lhs => rw [hθdec]
        exact integral_add_measure (spatialZ_integrable σ) (spatialZ_integrable (ν.withDensity (θ.rnDeriv ν)))
      _ = _ := by
        rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv θ ν)
          (Measure.rnDeriv_lt_top θ ν)]
        simp only [smul_eq_mul,α,mul_comm,add_comm]
  have hHmom : (∫ p, f p ∂(bridgeHellinger θ ν))=(∫ p, f p*d p ∂ν)+∫ p, f p ∂σ := by
    rw [bridgeHellinger_decomposition]
    change (∫ p, f p ∂(ν.withDensity h_d+σ))=_
    rw [integral_add_measure (spatialZ_integrable (ν.withDensity h_d)) (spatialZ_integrable σ),
      integral_withDensity_eq_integral_toReal_smul hDmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [h_d,smul_eq_mul,mul_comm]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      change spatialZ p*(ENNReal.ofReal (d p)).toReal=spatialZ p*d p
      rw [ENNReal.toReal_ofReal (show 0≤d p from sq_nonneg _)]
  have hBase : (∫ p, f p*(1-ρ p) ∂ν)=(∫ p, f p ∂ν)-(∫ p, f p*ρ p ∂ν) := by
    simp_rw [mul_sub,mul_one]
    exact integral_sub hZ hP
  have hDmom : (∫ p, f p*d p ∂ν)=(∫ p, f p*α p ∂ν)+(∫ p, f p ∂ν)-2*(∫ p, f p*ρ p ∂ν) := by
    have hA' : Integrable (fun p => f p*α p+f p) ν := hA.add hZ
    have hP' : Integrable (fun p => 2*(f p*ρ p)) ν := hP.const_mul _
    calc
      _ = ∫ p, (f p*α p+f p)-2*(f p*ρ p) ∂ν := by
        apply integral_congr_ae
        exact ae_of_all _ fun p => by
          change f p*d p=(f p*α p+f p)-2*(f p*ρ p)
          rw [hDf]
          ring
      _ = (∫ p, f p*α p+f p ∂ν)-(∫ p, 2*(f p*ρ p) ∂ν) := integral_sub hA' hP'
      _ = _ := by rw [integral_add hA hZ,integral_const_mul]
  change (∫ p, f p*(1-ρ p) ∂ν)=-(1/2)*((∫ p, f p ∂θ)-(∫ p, f p ∂ν))+
    (1/2)*(∫ p, f p ∂(bridgeHellinger θ ν))
  rw [hBase,hθmom,hHmom,hDmom]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
