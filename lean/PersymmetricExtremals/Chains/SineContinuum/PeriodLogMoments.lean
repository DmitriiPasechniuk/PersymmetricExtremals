import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Exact logarithmic moments in the four-integral certificate. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set MeasureTheory

theorem period_log_monomial_integral (k m : ℕ) :
    (∫ z in Ioo (0:ℝ) 1, z^((k:ℝ)+1/2)*log (1/z)^m) =
      (m.factorial:ℝ)/((k:ℝ)+3/2)^(m+1) := by
  let g (t : ℝ) := exp (-t)
  let f (z : ℝ) := z^((k:ℝ)+1/2)*log (1/z)^m
  have hg (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) : HasDerivWithinAt g (-g t) (Ioi 0) t := by
    have h := ((hasDerivAt_id t).neg.exp)
    change HasDerivAt g (exp (-t)*(-1)) t at h
    rw [mul_neg_one] at h
    exact h.hasDerivWithinAt
  have hinj : Function.Injective g := Real.exp_injective.comp neg_injective
  have himage : g '' Ioi (0:ℝ) = Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨exp_pos _, (exp_lt_one_iff).2 (neg_neg_of_pos ht)⟩
    · intro hz
      exact ⟨-log z, neg_pos_of_neg (log_neg hz.1 hz.2), by
        change exp (-(-log z))=z
        rw [neg_neg, exp_log hz.1]⟩
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg hinj.injOn f
  rw [himage] at h
  have he (t : ℝ) : |-g t| • f (g t) = t^m*exp (-(((k:ℝ)+3/2)*t)) := by
    unfold f g
    rw [abs_neg, abs_of_pos (exp_pos _), smul_eq_mul,
      log_div one_ne_zero (exp_ne_zero _), log_one, log_exp, zero_sub, neg_neg, ← exp_mul]
    calc
      _ = t^m*(exp (-t)*exp ((-t)*((k:ℝ)+1/2))) := by ring
      _ = _ := by rw [← exp_add]; congr 2; ring
  change (∫ z in Ioo (0:ℝ) 1, f z) = _
  rw [h]
  simp_rw [he]
  have hGamma := integral_rpow_mul_exp_neg_mul_Ioi (a := (m:ℝ)+1) (r := (k:ℝ)+3/2)
    (by positivity) (by positivity)
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial] at hGamma
  simp_rw [rpow_natCast] at hGamma
  rw [hGamma, show (m:ℝ)+1 = ↑(m+1) by norm_num,
    rpow_natCast, one_div_pow]
  ring

end

end PersymmetricExtremals.Chains.SineContinuum
