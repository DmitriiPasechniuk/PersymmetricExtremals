import PersymmetricExtremals.Chains.SineContinuum.PeriodLogMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Finite exact integration in the three variables used by the period certificate. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Real Set

/-- The terms are grouped in the article by the exponent of the constant log 2 after integration. -/
def periodPolynomialTerm (coefficient : ℝ) (k a b : ℕ) (z : ℝ) : ℝ :=
  coefficient * log (2:ℝ)^b * z^((k:ℝ)+1/2)*(-log z)^a

theorem period_log_monomial_integrable (k m : ℕ) :
    IntegrableOn (fun z : ℝ => z^((k:ℝ)+1/2)*(-log z)^m) (Ioo 0 1) := by
  let g (t : ℝ) := exp (-t)
  let f (z : ℝ) := z^((k:ℝ)+1/2)*(-log z)^m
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
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hg hinj.injOn f
  rw [himage] at hi
  apply hi.2
  have he (t : ℝ) : |-g t| • f (g t) = t^m*exp (-(((k:ℝ)+3/2)*t)) := by
    dsimp only [f,g]
    rw [abs_neg, abs_of_pos (exp_pos _), smul_eq_mul, log_exp, neg_neg, ← exp_mul]
    calc
      _ = t^m*(exp (-t)*exp ((-t)*((k:ℝ)+1/2))) := by ring
      _ = _ := by rw [← exp_add]; congr 2; ring
  simp_rw [he]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(m:ℝ)) (b:=(k:ℝ)+3/2)
    (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (by norm_num) (by positivity)
  simpa only [Real.rpow_one,Real.rpow_natCast,neg_mul] using h

theorem periodPolynomialTerm_integrable (coefficient : ℝ) (k a b : ℕ) :
    IntegrableOn (periodPolynomialTerm coefficient k a b) (Ioo 0 1) := by
  have hi := (period_log_monomial_integrable k a).const_mul (coefficient * log (2:ℝ)^b)
  change IntegrableOn (fun z => coefficient*log (2:ℝ)^b*z^((k:ℝ)+1/2)*(-log z)^a) (Ioo 0 1)
  simpa only [IntegrableOn,mul_assoc] using hi

theorem periodPolynomialTerm_integral (coefficient : ℝ) (k a b : ℕ) :
    (∫ z in Ioo (0:ℝ) 1, periodPolynomialTerm coefficient k a b z) =
      coefficient * log (2:ℝ)^b * ((a.factorial:ℝ)/((k:ℝ)+3/2)^(a+1)) := by
  unfold periodPolynomialTerm
  simp_rw [mul_assoc, ← log_inv, ← one_div, integral_const_mul, period_log_monomial_integral]

end

end PersymmetricExtremals.Chains.SineContinuum
