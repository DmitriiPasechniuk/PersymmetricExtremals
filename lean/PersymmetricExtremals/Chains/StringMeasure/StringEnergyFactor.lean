import PersymmetricExtremals.Chains.StringMeasure.StringBridgePositiveSpectrum

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState Real MeasureTheory

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem stringEnergy_positive_scale :
    0 < coupling m*varpi m hm ∧ 0 < stringShape m hm hc := by
  have hκ : 0 < coupling m := by
    unfold coupling
    exact div_pos (by norm_num) (packingKernel_eigenvalue_pos m hm 0)
  have hc' := mul_pos hκ (varpi_pos m hm hc)
  exact ⟨hc',mul_pos hc' (string_halfMeanDistance_pos m hm hc)⟩

theorem stringEnergy_prefactor :
    let μ := m.eigenvalue 0
    let v := varpi m hm
    let c := coupling m*v
    let b := halfMeanDistance m hm hc
    let h := stringShape m hm hc
    4*v^(3/2:ℝ)/(c^2*sqrt b) = μ^(3/2:ℝ)*sqrt (2/h) := by
  intro μ v c b h
  have hμ : 0 < μ := packingKernel_eigenvalue_pos m hm 0
  have hv : 0 < v := varpi_pos m hm hc
  have hb : 0 < b := string_halfMeanDistance_pos m hm hc
  have hc' : c = 2*v/μ := by
    unfold c coupling
    ring
  have hh : h = c*b := rfl
  have hr (x : ℝ) (hx : 0 ≤ x) : x^(3/2:ℝ) = x*sqrt x := by
    rw [sqrt_eq_rpow,show (3/2:ℝ) = 1+1/2 by norm_num,rpow_add' hx (by norm_num),rpow_one]
  have hs : 2/h = μ/(v*b) := by
    rw [hh,hc']
    field_simp [hμ.ne',hv.ne',hb.ne']
  rw [hr v hv.le,hr μ hμ.le,hs,sqrt_div hμ.le,sqrt_mul hv.le,hc']
  have hv₂ : (sqrt v)^2 = v := sq_sqrt hv.le
  have hμ₂ : (sqrt μ)^2 = μ := sq_sqrt hμ.le
  field_simp [hμ.ne',hv.ne',hb.ne',(sqrt_pos.2 hv).ne',(sqrt_pos.2 hb).ne']
  rw [← hv₂,← hμ₂]
  simp only [sqrt_sq (sqrt_nonneg _)]
  ring

end
end PersymmetricExtremals.Chains.StringMeasure
