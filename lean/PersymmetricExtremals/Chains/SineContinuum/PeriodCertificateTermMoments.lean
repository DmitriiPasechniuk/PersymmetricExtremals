import PersymmetricExtremals.Chains.SineContinuum.PeriodPolynomialIntegration
import PersymmetricExtremals.Chains.SineContinuum.PeriodCertificateTerms
import PersymmetricExtremals.Chains.SineContinuum.PeriodPolynomialBounds

/-! The executable interval computation groups the exact moments by the power of log 2. -/

namespace PersymmetricExtremals.Chains.SineContinuum

open MeasureTheory MvPolynomial Real Set

def periodTermMoment (t : PeriodTerm) : ℚ :=
  t.2*(t.1.logZ.factorial:ℚ)/((t.1.z:ℚ)+3/2)^(t.1.logZ+1)

def periodTermsMomentDegree : PeriodTerms → ℕ
  | [] => 0
  | t :: ts => max t.1.logTwo (periodTermsMomentDegree ts)

def periodTermsMomentCoefficient (b : ℕ) : PeriodTerms → ℚ
  | [] => 0
  | t :: ts =>
      (if b=t.1.logTwo then periodTermMoment t else 0)+periodTermsMomentCoefficient b ts

def periodTermsMomentLower (terms : PeriodTerms) : ℚ :=
  ∑ b ∈ Finset.range (periodTermsMomentDegree terms+1),
    min (periodTermsMomentCoefficient b terms*periodRatLogLower^b)
        (periodTermsMomentCoefficient b terms*periodRatLogUpper^b)

def periodTermsMomentUpper (terms : PeriodTerms) : ℚ :=
  ∑ b ∈ Finset.range (periodTermsMomentDegree terms+1),
    max (periodTermsMomentCoefficient b terms*periodRatLogLower^b)
        (periodTermsMomentCoefficient b terms*periodRatLogUpper^b)

private theorem periodTermMoment_degree_le (terms : PeriodTerms) (t : PeriodTerm) (ht : t ∈ terms) :
    t.1.logTwo ≤ periodTermsMomentDegree terms := by
  induction terms with
  | nil => cases ht
  | cons s ss ih =>
    rcases List.mem_cons.mp ht with h | h
    · subst s
      exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem periodTerm_weighted_eval {z : ℝ} (hz : z ∈ Ioo 0 1) (t : PeriodTerm) :
    sqrt z*periodPolynomialEval z (log 2) (periodTermPolynomial t) =
      periodPolynomialTerm (t.2:ℝ) t.1.z t.1.logZ t.1.logTwo z := by
  simp only [periodTermPolynomial,map_mul,map_pow]
  have hx (j : Fin 3) :
      periodPolynomialEval z (log 2) (X j) = (![z,-log z,log 2] : Fin 3 → ℝ) j := by
    simp [periodPolynomialEval]
  have hC (r : ℚ) : periodPolynomialEval z (log 2) (C r) = (r:ℝ) := by
    simp [periodPolynomialEval]
  rw [hC,periodRatX,periodRatL,periodRatC,hx,hx,hx]
  change sqrt z*((t.2:ℝ)*z^t.1.z*(-log z)^t.1.logZ*(log 2)^t.1.logTwo) = _
  rw [periodPolynomialTerm,sqrt_eq_rpow,rpow_add hz.1,rpow_natCast]
  ring

theorem periodTerms_weighted_integrable (terms : PeriodTerms) :
    IntegrableOn (fun z => sqrt z*periodPolynomialEval z (log 2) (periodTermsPolynomial terms))
      (Ioo (0:ℝ) 1) := by
  induction terms with
  | nil => simp [periodTermsPolynomial]
  | cons t ts ih =>
    apply ((periodPolynomialTerm_integrable (t.2:ℝ) t.1.z t.1.logZ t.1.logTwo).add ih).congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with z hz
    change periodPolynomialTerm (t.2:ℝ) t.1.z t.1.logZ t.1.logTwo z +
      sqrt z*periodPolynomialEval z (log 2) (periodTermsPolynomial ts) = _
    rw [← periodTerm_weighted_eval hz,periodTermsPolynomial,map_add,mul_add]

theorem periodTerms_weighted_integral_at_degree
    (terms : PeriodTerms) (B : ℕ) (hB : ∀ t ∈ terms, t.1.logTwo < B) :
    (∫ z in Ioo (0:ℝ) 1, sqrt z*periodPolynomialEval z (log 2) (periodTermsPolynomial terms)) =
      ∑ b ∈ Finset.range B, (periodTermsMomentCoefficient b terms:ℝ)*log (2:ℝ)^b := by
  induction terms with
  | nil => simp [periodTermsPolynomial,periodTermsMomentCoefficient]
  | cons t ts ih =>
    have he (z : ℝ) (hz : z ∈ Ioo 0 1) :
      sqrt z*periodPolynomialEval z (log 2) (periodTermsPolynomial (t::ts)) =
        periodPolynomialTerm (t.2:ℝ) t.1.z t.1.logZ t.1.logTwo z +
          sqrt z * periodPolynomialEval z (log 2) (periodTermsPolynomial ts) := by
      rw [periodTermsPolynomial,map_add,mul_add,periodTerm_weighted_eval hz]
    have hts : ∀ u ∈ ts, u.1.logTwo < B := fun u hu => hB u (List.mem_cons_of_mem t hu)
    rw [setIntegral_congr_fun measurableSet_Ioo he,
      integral_add (periodPolynomialTerm_integrable (t.2:ℝ) t.1.z t.1.logZ t.1.logTwo)
        (periodTerms_weighted_integrable ts), periodPolynomialTerm_integral,ih hts]
    simp only [periodTermsMomentCoefficient,Rat.cast_add,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single t.1.logTwo]
    · rw [ite_eq_left rfl]
      push_cast [periodTermMoment]
      ring
    · intro b _ hb
      simp [hb]
    · intro h
      exact (h (Finset.mem_range.mpr (hB t (by simp)))).elim

theorem periodTerms_weighted_moment_bounds (terms : PeriodTerms) :
    (periodTermsMomentLower terms:ℝ) ≤
      (∫ z in Ioo (0:ℝ) 1, sqrt z*periodPolynomialEval z (log 2) (periodTermsPolynomial terms)) ∧
    (∫ z in Ioo (0:ℝ) 1, sqrt z*periodPolynomialEval z (log 2) (periodTermsPolynomial terms)) ≤
      (periodTermsMomentUpper terms:ℝ) := by
  rw [periodTerms_weighted_integral_at_degree _ (periodTermsMomentDegree terms+1)
    (fun t ht => Nat.lt_succ_of_le (periodTermMoment_degree_le terms t ht))]
  obtain ⟨hPos,hLo,hHi⟩ := period_log_constant_bounds
  have h (b : ℕ) := period_mul_bounds_of_interval
    (c:=(periodTermsMomentCoefficient b terms:ℝ))
    (pow_le_pow_left₀ hPos hLo b) (pow_le_pow_left₀ (hPos.trans hLo) hHi b)
  unfold periodTermsMomentLower periodTermsMomentUpper
  push_cast
  exact ⟨Finset.sum_le_sum (fun b _ => (h b).1), Finset.sum_le_sum (fun b _ => (h b).2)⟩

end PersymmetricExtremals.Chains.SineContinuum
