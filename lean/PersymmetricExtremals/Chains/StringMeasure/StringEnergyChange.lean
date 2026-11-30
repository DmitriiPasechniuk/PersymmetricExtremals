import PersymmetricExtremals.Chains.StringMeasure.StringExpSolutions
import PersymmetricExtremals.Chains.StringMeasure.QuantileDerivative

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory Filter Real
open scoped ENNReal

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

private theorem rpow_three_halves (x : ℝ) (hx : 0 ≤ x) : x^(3/2:ℝ) = x*sqrt x := by
  rw [sqrt_eq_rpow,show (3/2:ℝ) = 1+1/2 by norm_num,rpow_add' hx (by norm_num),rpow_one]

/-- Change of variables for the energy through the physical density,
and then through the probability quantile. -/
theorem stringEnergy_change_of_variables :
    let U := groundProduct m hm ∘ (coordinateIso m hm hc).symm
    let ρ := stringDensity m hm hc
    let ν := varpi m hm
    let Y := stringQuantile m hm hc
    m.energy = ENNReal.ofReal (ν^(3/2:ℝ)) *
      (∫⁻ y, ENNReal.ofReal (ρ y^(3/2:ℝ)/(U y)^2)) ∧
    m.energy = ENNReal.ofReal (4*ν^(3/2:ℝ)) *
      (∫⁻ p, ENNReal.ofReal (sqrt (ρ (Y p))*(stringExpGreen m hm hc (Y p) (Y p))^2)
        ∂unitMeasure) := by
  let e := coordinateIso m hm hc
  let U := groundProduct m hm ∘ e.symm
  let ρ := stringDensity m hm hc
  let ν := varpi m hm
  let Y := stringQuantile m hm hc
  let μ := stringMeasure m hm hc
  let g (y : ℝ) := ENNReal.ofReal (sqrt (ρ y)/(U y)^2)
  let d (x : ℝ) := ENNReal.ofReal (m.value x*groundProduct m hm x/ν)
  have hν : 0 < ν := varpi_pos m hm hc
  have hρ (y : ℝ) : 0 ≤ ρ y := stringDensity_nonneg m hm hc y
  have hU (y : ℝ) : 0 < U y := groundProduct_pos m hm hc (e.symm y)
  have hUM : Measurable U := (groundProduct_continuous m hm hc).measurable.comp
    e.symm.continuous.measurable
  have hρM : Measurable ρ := stringDensity_measurable m hm hc
  have hg : Measurable g := ((continuous_sqrt.measurable.comp hρM).div (hUM.pow_const 2)).ennreal_ofReal
  have hd : Measurable d := ((m.measurable.mul
    (groundProduct_continuous m hm hc).measurable).div_const _).ennreal_ofReal
  have hmass : m.energy = ENNReal.ofReal (ν^(3/2:ℝ)) * (∫⁻ y, g y ∂μ) := by
    have hμ : μ = (volume.withDensity d).map (coordinate m hm) := stringMeasure_eq_map m hm hc
    rw [hμ,lintegral_map hg (coordinate_continuous m hm hc).measurable]
    change m.energy = ENNReal.ofReal (ν^(3/2:ℝ)) *
      (∫⁻ x, (g ∘ coordinate m hm) x ∂volume.withDensity d)
    rw [lintegral_withDensity_eq_lintegral_mul volume hd
      (hg.comp (coordinate_continuous m hm hc).measurable)]
    rw [← lintegral_const_mul _ (hd.mul (hg.comp (coordinate_continuous m hm hc).measurable))]
    unfold PackingDensity.energy
    congr 1
    funext x
    let V := groundProduct m hm x
    have hV : 0 < V := groundProduct_pos m hm hc x
    have hm0 := m.nonneg x
    have hcomp : U (coordinate m hm x) = V := congrArg (groundProduct m hm) (e.symm_apply_apply x)
    change ENNReal.ofReal (m.value x^(3/2:ℝ)) =
      ENNReal.ofReal (ν^(3/2:ℝ))*(d x*g (coordinate m hm x))
    unfold g d
    rw [hcomp,show ρ (coordinate m hm x) = m.value x*V^2/ν from stringDensity_at_coordinate m hm hc x,
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hm0 hV.le) hν.le),
      ← ENNReal.ofReal_mul (rpow_nonneg hν.le _)]
    congr 1
    rw [rpow_three_halves _ hm0,rpow_three_halves _ hν.le,
      sqrt_div (mul_nonneg hm0 (sq_nonneg _)),sqrt_mul hm0,sqrt_sq hV.le]
    field_simp [hV.ne',hν.ne',(sqrt_pos.2 hν).ne']
  refine ⟨?_,?_⟩
  · have h := lintegral_withDensity_eq_lintegral_mul volume hρM.ennreal_ofReal hg
    change (∫⁻ y, g y ∂μ) = _ at h
    rw [hmass,h]
    congr 1
    apply lintegral_congr
    intro y
    change ENNReal.ofReal (ρ y)*ENNReal.ofReal (sqrt (ρ y)/(U y)^2) = _
    rw [← ENNReal.ofReal_mul (hρ y)]
    congr 1
    rw [rpow_three_halves _ (hρ y),mul_div_assoc]
  · rw [hmass]
    have hY : unitMeasure.map Y = μ := quantile_map_volume
    have hYm : AEMeasurable Y unitMeasure := quantile_aemeasurable
    rw [← hY,lintegral_map' hg.aemeasurable hYm]
    have hc : ENNReal.ofReal (4*ν^(3/2:ℝ)) =
        ENNReal.ofReal (ν^(3/2:ℝ))*4 := by
      rw [mul_comm (4:ℝ),ENNReal.ofReal_mul (rpow_nonneg hν.le _)]
      norm_num
    rw [hc,mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞) ≠ ∞)]
    apply lintegral_congr
    intro p
    rw [stringExpGreen_diagonal]
    unfold g
    rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    change sqrt (ρ (Y p))/(U (Y p))^2 =
      4*(sqrt (ρ (Y p))*(1/(2*U (Y p)))^2)
    field_simp [(hU (Y p)).ne']
    ring

end
end PersymmetricExtremals.Chains.StringMeasure
