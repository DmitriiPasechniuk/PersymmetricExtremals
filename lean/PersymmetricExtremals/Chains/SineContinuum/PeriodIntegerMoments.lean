import PersymmetricExtremals.Chains.SineContinuum.PeriodCertificateTermMoments
import Mathlib.Algebra.GCDMonoid.Finset

/-! Exact moment sums with a common integer denominator, with division at the end. -/

namespace PersymmetricExtremals.Chains.SineContinuum

def periodMomentCommonDenominator (degree logDegree : ℕ) : ℕ :=
  ((Finset.range degree).lcm (fun k => 2*k+3))^(logDegree+1)

theorem periodMomentCommonDenominator_ne_zero (degree logDegree : ℕ) :
    periodMomentCommonDenominator degree logDegree ≠ 0 := by
  unfold periodMomentCommonDenominator
  apply pow_ne_zero
  exact Finset.lcm_ne_zero_iff.2 (fun k _ => by positivity)

theorem periodIntegerMomentDenominator_dvd_common {e : PeriodExponents} {degree logDegree : ℕ}
    (hk : e.z < degree) (ha : e.logZ ≤ logDegree) :
    periodIntegerMomentDenominator e ∣ periodMomentCommonDenominator degree logDegree := by
  have h : 2*e.z+3 ∣ (Finset.range degree).lcm (fun k => 2*k+3) :=
    Finset.dvd_lcm (Finset.mem_range.mpr hk)
  exact pow_dvd_pow_of_dvd_of_le h (Nat.succ_le_succ ha)

private theorem periodIntegerMomentDenominator_pos (e : PeriodExponents) :
    0 < periodIntegerMomentDenominator e := by unfold periodIntegerMomentDenominator; positivity

private theorem periodIntegerSingleMoment_div (D : ℕ) (term : PeriodExponents × ℤ)
    (hD : D ≠ 0) (hdiv : periodIntegerMomentDenominator term.1 ∣ D) :
    (periodIntegerSingleMoment D term:ℚ)/(D:ℚ) =
      periodTermMoment (term.1, (term.2:ℚ)) := by
  let d := periodIntegerMomentDenominator term.1
  have hd : (d:ℚ) ≠ 0 := by exact_mod_cast (periodIntegerMomentDenominator_pos term.1).ne'
  have hD' : (D:ℚ) ≠ 0 := by exact_mod_cast hD
  have he : ((D/d:ℕ):ℚ)*(d:ℚ)=(D:ℚ) := by exact_mod_cast (Nat.div_mul_cancel hdiv)
  have hr : (((term.1.z:ℚ)+3/2)^ (term.1.logZ+1)) =
      (d:ℚ)/(2:ℚ)^(term.1.logZ+1) := by
    unfold d periodIntegerMomentDenominator
    push_cast
    rw [← div_pow]
    congr 1
    ring
  unfold periodIntegerSingleMoment periodTermMoment
  change ↑(term.2*(term.1.logZ.factorial:ℤ)*(2:ℤ)^(term.1.logZ+1)*((D/d:ℕ):ℤ))/(D:ℚ) =
    (term.2:ℚ)*(term.1.logZ.factorial:ℚ)/(((term.1.z:ℚ)+3/2)^(term.1.logZ+1))
  have he' : ((D/d:ℕ):ℚ)/(D:ℚ) = 1/(d:ℚ) :=
    (div_eq_div_iff hD' hd).2 (by simpa only [one_mul] using he)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat]
  rw [mul_div_assoc,he',hr,div_div_eq_mul_div]
  ring

theorem periodIntegerGroupedMoment_div (D b : ℕ) (terms : PeriodTermsOver ℤ)
    (hD : D ≠ 0) (hdiv : ∀ t ∈ terms, periodIntegerMomentDenominator t.1 ∣ D) :
    (periodIntegerGroupedMoment D b terms:ℚ)/(D:ℚ) =
      periodTermsMomentCoefficient b (periodTermsMap (Int.castRingHom ℚ) terms) := by
  induction terms with
  | nil => simp [periodIntegerGroupedMoment,periodTermsMomentCoefficient,periodTermsMap]
  | cons term rest ih =>
    have ht := periodIntegerSingleMoment_div D term hD (hdiv term (by simp))
    have hrest := ih (fun t ht => hdiv t (List.mem_cons_of_mem term ht))
    change (((if b=term.1.logTwo then periodIntegerSingleMoment D term else 0) +
      periodIntegerGroupedMoment D b rest:ℤ):ℚ)/(D:ℚ) =
      (if b=term.1.logTwo then periodTermMoment (term.1,(term.2:ℚ)) else 0) +
        periodTermsMomentCoefficient b (periodTermsMap (Int.castRingHom ℚ) rest)
    by_cases h : b=term.1.logTwo
    · rw [ite_eq_left h,ite_eq_left h]
      push_cast
      rw [add_div,ht,hrest]
    · rw [ite_eq_right h,ite_eq_right h,zero_add,zero_add,hrest]

end PersymmetricExtremals.Chains.SineContinuum
