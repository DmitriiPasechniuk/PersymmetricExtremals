import PersymmetricExtremals.Chains.SineContinuum.PeriodTermArithmetic

/-! Polynomial meaning of integer multiplication witnesses checked one slice at a time. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable def periodIntegerPolynomial (terms : PeriodTermsOver ℤ) : PeriodRatPolynomial :=
  periodTermsPolynomial (periodTermsMap (Int.castRingHom ℚ) terms)

private theorem periodIntegerPolynomial_nil :
    periodIntegerPolynomial [] = 0 := rfl

@[simp] theorem periodIntegerPolynomial_add (a b : PeriodTermsOver ℤ) :
    periodIntegerPolynomial (periodTermsAdd a b) =
      periodIntegerPolynomial a + periodIntegerPolynomial b := by
  simp only [periodIntegerPolynomial,periodTermsAdd_map,periodTermsAdd_polynomial]

@[simp] theorem periodIntegerPolynomial_mul (a b : PeriodTermsOver ℤ) :
    periodIntegerPolynomial (periodTermsMul a b) =
      periodIntegerPolynomial a * periodIntegerPolynomial b := by
  simp only [periodIntegerPolynomial,periodTermsMul_map,periodTermsMul_polynomial]

@[simp] theorem periodIntegerPolynomial_constant (value : ℤ) :
    periodIntegerPolynomial (periodIntegerConstant value) = MvPolynomial.C (value:ℚ) := by
  change periodTermsPolynomial (periodTermConstant (value:ℚ)) = _
  exact periodTermConstant_polynomial _

theorem periodIntegerPolynomial_pow (terms : PeriodTermsOver ℤ) (n : ℕ) :
    periodIntegerPolynomial (periodTermsPow terms n) = (periodIntegerPolynomial terms)^n := by
  simp only [periodIntegerPolynomial,periodTermsPow_map,periodTermsPow_polynomial]


theorem periodIntegerPolynomial_checked_product (right : PeriodTermsOver ℤ)
    (witnesses : List (PeriodTermsOver ℤ × PeriodTermsOver ℤ))
    (h : ∀ slice ∈ witnesses, periodTermsMul slice.1 right = slice.2) :
    periodIntegerPolynomial (periodIntegerTermsFold (witnesses.map Prod.snd)) =
      periodIntegerPolynomial (periodIntegerTermsFold (witnesses.map Prod.fst)) *
        periodIntegerPolynomial right := by
  induction witnesses with
  | nil => simp [periodIntegerTermsFold,periodIntegerPolynomial_nil]
  | cons slice tail ih =>
    have hs := h slice (by simp)
    have ht := ih (fun p hp => h p (List.mem_cons_of_mem slice hp))
    simp only [List.map_cons,periodIntegerTermsFold,periodIntegerPolynomial_add,ht,← hs,
      periodIntegerPolynomial_mul,add_mul]

end PersymmetricExtremals.Chains.SineContinuum
