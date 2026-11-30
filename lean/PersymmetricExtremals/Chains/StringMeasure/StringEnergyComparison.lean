import PersymmetricExtremals.Chains.Continuum.PackingTopComparison
import PersymmetricExtremals.Chains.StringMeasure.StringEnergyMeasure
import PersymmetricExtremals.Chains.StringMeasure.BridgeDiagonalComparison
import PersymmetricExtremals.Chains.SineContinuum.SpatialCanonicalEnergy

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState SineContinuum Real MeasureTheory
noncomputable section

/-- The shape factor relating a packed string to the energy at the reference shape. -/
def packingOmega (h : ℝ) : ℝ := (min 1 (4*h))^2/sqrt (4*h)

private theorem rpow_three_halves {x : ℝ} (hx : 0≤x) : x^(3/2:ℝ)=x*sqrt x := by
  rw [show (3/2:ℝ)=1+1/2 by norm_num, rpow_add' hx (by norm_num),rpow_one,← sqrt_eq_rpow]

/-- The linear estimate for the factor in the packed density energy. -/
theorem packingOmega_lower {h : ℝ} (hh : 0<h) : 1-6*|h-1/4|≤packingOmega h := by
  let x := 4*h
  have hx : 0<x := by unfold x; positivity
  have hr := sqrt_pos.2 hx
  have hs := sq_sqrt hx.le
  change 1-6*|h-1/4|≤(min 1 x)^2/sqrt x
  have ha : |x-1|=4*|h-1/4| := by
    rw [show x-1=4*(h-1/4) by unfold x; ring,abs_mul]
    norm_num
  by_cases hb : x≤1
  · rw [min_eq_right hb]
    have he : x^2/sqrt x=x*sqrt x := (div_eq_iff hr.ne').2 (by
      calc
        x^2=x*(sqrt x)^2 := by rw [hs]; ring
        _ = _ := by ring)
    rw [he,← rpow_three_halves hx.le]
    linarith only [packingThreeHalves_lower hx.le,ha]
  · have hge : 1≤x := (le_of_not_ge hb)
    rw [min_eq_left hge,one_pow]
    have hroot : 1≤sqrt x := by simpa only [sqrt_one] using sqrt_le_sqrt hge
    have hroot' : sqrt x≤x := by
      calc
        sqrt x=sqrt x*1 := (mul_one _).symm
        _ ≤ sqrt x*sqrt x := mul_le_mul_of_nonneg_left hroot hr.le
        _ = x := by rw [← pow_two,hs]
    have he : 1-1/sqrt x=(sqrt x-1)/sqrt x := by rw [sub_div,div_self hr.ne']
    have hd : 1-1/sqrt x≤x-1 := by
      rw [he]
      exact (div_le_self (sub_nonneg.mpr hroot) hroot).trans (sub_le_sub_right hroot' 1)
    rw [abs_of_nonneg (sub_nonneg.mpr hge)] at ha
    linarith only [ha,hd,abs_nonneg (h-1/4)]

/-- The reference spectral prefactor, in the normalization used by the article. -/
theorem packingReference_energy_factor :
    (referenceEigenvalue 0)^(3/2:ℝ)*sqrt 8*(π^3/64*cSin)=cSin := by
  have hΛ : referenceEigenvalue 0=8/π^2 := by norm_num [referenceEigenvalue]
  have hs : (sqrt 8)^2=(8:ℝ) := sq_sqrt (by norm_num)
  rw [rpow_three_halves (referenceEigenvalue_pos 0).le,hΛ,sqrt_div (by norm_num : (0:ℝ)≤8),sqrt_sq pi_pos.le]
  calc
    _ = (sqrt 8)^2/8*cSin := by field_simp [pi_ne_zero]; ring
    _ = cSin := by rw [hs]; ring

/-- Comparison of the packed-density energy with the same string at
  the reference shape. It also applies if the integral is expressed in `ℝ≥0∞`. -/
theorem stringEnergy_packing_lower (m : PackingDensity) (hm : 0<∫ x, m.value x)
    (hc : HasCompactSupport m.value) :
    let h := stringShape m hm hc
    ENNReal.ofReal ((m.eigenvalue 0)^(3/2:ℝ)*sqrt 8*packingOmega h) *
      measureEnergy (stringThetaUnit m hm hc) (1/4) ≤ m.energy := by
  intro h
  let a := (m.eigenvalue 0)^(3/2:ℝ)*sqrt (2/h)
  let c := (min 1 (4*h))^2
  let θ := stringThetaUnit m hm hc
  have hh : 0<h := (stringEnergy_positive_scale m hm hc).2
  have hμ := packingKernel_eigenvalue_pos m hm 0
  have ha : 0≤a := mul_nonneg (rpow_nonneg hμ.le _) (sqrt_nonneg _)
  have hs : sqrt (2/h)=sqrt 8/sqrt (4*h) := by
    rw [← sqrt_div (by norm_num : (0:ℝ)≤8)]
    congr 1
    field_simp [hh.ne']
    norm_num
  have hp : a*c=(m.eigenvalue 0)^(3/2:ℝ)*sqrt 8*packingOmega h := by
    unfold a c packingOmega
    rw [hs]
    ring
  calc
    _ = ENNReal.ofReal a * (ENNReal.ofReal c * measureEnergy θ (1/4)) := by
      rw [← mul_assoc,← ENNReal.ofReal_mul ha,hp]
    _ ≤ ENNReal.ofReal a * measureEnergy θ h := mul_le_mul' le_rfl (measureEnergy_compare θ hh.le)
    _ = m.energy := (stringEnergy_measure_formula m hm hc).symm

end
end PersymmetricExtremals.Chains.StringMeasure
