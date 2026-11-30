import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

namespace PersymmetricExtremals.Finite.CosineModel

open Real
noncomputable section

/-- Wendel's bounds for a fractional shift of the positive Gamma function. -/
theorem gamma_fractional_shift_bounds {x s : ℝ} (hx : 0<x) (hs : 0<s) (hS : s<1) :
    x/(x+s)^(1-s)≤Gamma (x+s)/Gamma x ∧ Gamma (x+s)/Gamma x≤x^s := by
  have hc : 0<1-s := sub_pos.mpr hS
  have hx' : 0<x+1 := by positivity
  have hxs : 0<x+s := add_pos hx hs
  have hxs' : 0<x+s+1 := by positivity
  have hG : 0<Gamma x := Gamma_pos_of_pos hx
  have hGS : 0<Gamma (x+s) := Gamma_pos_of_pos hxs
  have hHi := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx hx' hc hs (by ring)
  rw [show (1-s)*x+s*(x+1)=x+s by ring,Gamma_add_one hx.ne',mul_rpow hx.le hG.le] at hHi
  have hH : Gamma x^(1-s)*(x^s*Gamma x^s)=x^s*Gamma x := by
    rw [mul_left_comm,← rpow_add hG,sub_add_cancel,rpow_one]
  rw [hH] at hHi
  have hLo := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hxs hxs' hs hc (by ring)
  rw [show s*(x+s)+(1-s)*(x+s+1)=x+1 by ring,Gamma_add_one hx.ne',
    Gamma_add_one hxs.ne',mul_rpow hxs.le hGS.le] at hLo
  have hL : Gamma (x+s)^s*((x+s)^(1-s)*Gamma (x+s)^(1-s))=
      (x+s)^(1-s)*Gamma (x+s) := by
    rw [mul_left_comm,← rpow_add hGS,show s+(1-s)=1 by ring,rpow_one]
  rw [hL] at hLo
  constructor
  · apply (div_le_div_iff₀ (rpow_pos_of_pos hxs _) hG).mpr
    simpa only [mul_comm] using hLo
  · exact (div_le_iff₀ hG).mpr hHi

end
end PersymmetricExtremals.Finite.CosineModel
