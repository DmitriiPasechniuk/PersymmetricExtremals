import PersymmetricExtremals.Chains.StringMeasure.StringGreenBridge
import PersymmetricExtremals.Chains.StringMeasure.StringEnergyChange
import PersymmetricExtremals.Chains.StringMeasure.StringEnergyFactor
import PersymmetricExtremals.Chains.StringMeasure.QuantileRadonNikodym

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState Real MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem stringEnergy_density_sqrt :
    ∀ᵐ p ∂unitMeasure,
      sqrt (stringDensity m hm hc (stringQuantile m hm hc p)) =
        bridgeWeight p / (sqrt (halfMeanDistance m hm hc)*sqrt (stringThetaDensity m hm hc p)) := by
  have hb := string_halfMeanDistance_pos m hm hc
  filter_upwards [stringThetaDensity_formula m hm hc] with p hp
  have hw : 0 ≤ bridgeWeight p := sqrt_nonneg _
  rw [hp.2,sqrt_div (sq_nonneg _),sqrt_sq hw,sqrt_mul hb.le]

theorem unitPoint_volume_map :
    (volume.comap (Subtype.val : UnitPoint → ℝ)).map Subtype.val = unitMeasure := by
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioo).map_comap,Subtype.range_coe]
  rfl

theorem stringEnergy_measure_formula :
    let θ := stringThetaUnit m hm hc
    let h := stringShape m hm hc
    m.energy =
      ENNReal.ofReal ((m.eigenvalue 0)^(3/2:ℝ)*sqrt (2/h)) * measureEnergy θ h := by
  intro θ h
  let η := volume.comap (Subtype.val : UnitPoint → ℝ)
  let Y := stringQuantile m hm hc
  let ρ := stringDensity m hm hc
  let d := stringThetaDensity m hm hc
  let b := halfMeanDistance m hm hc
  let c := coupling m*varpi m hm
  let a := (4:ℝ)*(varpi m hm)^(3/2:ℝ)
  let F := a/(c^2*sqrt b)
  let S := bridgeDiagonal θ h
  have hC := (stringEnergy_positive_scale m hm hc).1
  have hb := string_halfMeanDistance_pos m hm hc
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (rpow_nonneg (varpi_pos m hm hc).le _)
  have hF : 0 ≤ F := by
    unfold F
    exact div_nonneg ha (mul_nonneg (sq_nonneg _) (sqrt_nonneg _))
  have hX := (stringEnergy_change_of_variables m hm hc).2
  have hI : (∫⁻ p, ENNReal.ofReal (sqrt (ρ (Y p))*(stringExpGreen m hm hc (Y p) (Y p))^2) ∂unitMeasure) =
      ∫⁻ p : UnitPoint, ENNReal.ofReal (sqrt (ρ (Y p))*(stringExpGreen m hm hc (Y p) (Y p))^2) ∂η :=
    (lintegral_subtype_comap (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo _).symm
  rw [hX,hI,← stringEnergy_prefactor m hm hc]
  change ENNReal.ofReal a * (∫⁻ p : UnitPoint,
    ENNReal.ofReal (sqrt (ρ (Y p))*(stringExpGreen m hm hc (Y p) (Y p))^2) ∂η) =
    ENNReal.ofReal F * measureEnergy θ h
  unfold measureEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  have hAE (P : ℝ → Prop) (hp : ∀ᵐ p ∂unitMeasure, P p) :
      ∀ᵐ p : UnitPoint ∂η, P p := by
    apply ae_of_ae_map measurable_subtype_coe.aemeasurable
    rwa [unitPoint_volume_map]
  let := stringTheta_probability m hm hc
  filter_upwards [hAE _ (stringEnergy_density_sqrt m hm hc),
    hAE _ (stringThetaDensity_formula m hm hc),
    hAE _ (ae_no_atoms_unitMeasure (stringTheta m hm hc))] with p hρ hd hAtom
  have hdPos : 0 < sqrt (d p) := sqrt_pos.2 hd.1
  have hS : stringExpGreen m hm hc (Y p) (Y p) = S p/c := by
    have he := stringExpGreen_bridge_diagonal m hm hc p hAtom
    change c*stringExpGreen m hm hc (Y p) (Y p) = S p at he
    exact (eq_div_iff hC.ne').2 ((mul_comm _ c).trans he)
  have ht : θ.map Subtype.val = stringTheta m hm hc := stringThetaUnit_map m hm hc
  rw [ht]
  change ENNReal.ofReal a * ENNReal.ofReal (sqrt (ρ (Y p))*
      (stringExpGreen m hm hc (Y p) (Y p))^2) =
    ENNReal.ofReal F * (ENNReal.ofReal (bridgeWeight p*(S p)^2) / ENNReal.ofReal (sqrt (d p)))
  change sqrt (ρ (Y p)) = bridgeWeight p/(sqrt b*sqrt (d p)) at hρ
  rw [hρ,hS,← ENNReal.ofReal_div_of_pos hdPos,← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hF]
  congr 1
  unfold F
  have hc₀ : c ≠ 0 := hC.ne'
  have hb₀ : sqrt b ≠ 0 := (sqrt_pos.2 hb).ne'
  field_simp [hc₀,hb₀,hdPos.ne']

end
end PersymmetricExtremals.Chains.StringMeasure
