import PersymmetricExtremals.Chains.SineContinuum.PeriodRationalPolynomials
import PersymmetricExtremals.Chains.SineContinuum.PeriodTermArithmetic

/-! Executable coefficient lists for the two concrete certificate polynomials. -/

namespace PersymmetricExtremals.Chains.SineContinuum

open MvPolynomial

local notation "Q" => periodTermConstant
local infixl:65 " +ₜ " => periodTermsAdd
local infixl:65 " -ₜ " => periodTermsSub
local infixl:70 " *ₜ " => periodTermsMul

private def regularTerms : PeriodTerms :=
  periodTermsSum (fun k => Q (periodRatRegularFactor k) *ₜ periodTermsPow periodTermZ k) 31

private def logarithmicTerms : PeriodTerms :=
  periodTermsSum (fun k => Q (periodRatRegularFactor k) *ₜ
    (Q 5 *ₜ periodTermLogTwo +ₜ periodTermLogZ -ₜ Q (periodRatCorrection k)) *ₜ
      periodTermsPow periodTermZ k) 31

private def sqrtTerms : PeriodTerms :=
  periodTermsSum (fun k => Q (periodRatChooseHalf k*(-1:ℚ)^k/(2:ℚ)^k) *ₜ
    periodTermsPow periodTermZ k) 31

private def logTerms : PeriodTerms :=
  periodTermsNeg (periodTermsSum (fun k => Q (1/(((k:ℚ)+1)*(2:ℚ)^(k+1))) *ₜ
    periodTermsPow periodTermZ (k+1)) 30)

private def periodTermsCoordinateX : PeriodTerms := Q 1 -ₜ periodTermZ
private def periodTermsCoordinateY : PeriodTerms := Q 2 *ₜ periodTermZ -ₜ periodTermsPow periodTermZ 2

private def periodTermsJ : ℕ → PeriodTerms
  | 0 => periodTermLogTwo +ₜ periodTermLogZ +ₜ logTerms
  | i+1 => Q (1/((i:ℚ)+1)) *ₜ periodTermsCoordinateX +ₜ
      Q (1-1/(2*((i:ℚ)+1))) *ₜ periodTermsCoordinateY *ₜ periodTermsJ i

private def periodTermsBracket (n : ℕ) : PeriodTerms :=
  Q (2*(-1:ℚ)^n) -ₜ Q 2 *ₜ periodTermsCoordinateX *ₜ
    periodTermsSum (fun i => Q (periodRatCoefficient n i*((i:ℚ)+1/2)) *ₜ periodTermsJ i) (n+1)

def periodTruncatedProductTerms (n : ℕ) : PeriodTerms :=
  sqrtTerms *ₜ periodTermsPow regularTerms 2 *ₜ periodTermsPow logarithmicTerms 2 *ₜ periodTermsBracket n

private def periodTermsLambda : PeriodTerms := Q 5 *ₜ periodTermLogTwo +ₜ periodTermLogZ

private def periodTermsBracketMajorant (n : ℕ) : PeriodTerms :=
  Q 2 +ₜ Q (2*periodRatModeWeight n) *ₜ (periodTermLogTwo +ₜ Q periodRatEpsilonL +ₜ periodTermLogZ)

def periodProductErrorTerms (n : ℕ) : PeriodTerms :=
  Q (periodRatDPlus^4) *ₜ periodTermsPow periodTermsLambda 2 *ₜ
    ((Q periodRatEpsilonS +ₜ Q (2*periodRatEpsilonA/periodRatDPlus) *ₜ (Q 1 +ₜ periodTermsLambda)) *ₜ
      periodTermsBracketMajorant n +ₜ Q (2*periodRatModeWeight n*periodRatEpsilonL))

private theorem periodTermsJ_polynomial (i : ℕ) :
    periodTermsPolynomial (periodTermsJ i) = periodRatJTruncated i := by
  induction i with
  | zero => simp [periodTermsJ,periodRatJTruncated,logTerms,periodRatTruncatedLog]
  | succ i ih => simp [periodTermsJ,periodRatJTruncated,periodTermsCoordinateX,periodTermsCoordinateY,
      periodRatCoordinateX,periodRatCoordinateY,ih,map_ofNat]

theorem periodTruncatedProductTerms_polynomial (n : ℕ) :
    periodTermsPolynomial (periodTruncatedProductTerms n) = periodRatWeightProduct n := by
  simp [periodTruncatedProductTerms,periodRatWeightProduct,sqrtTerms,periodRatTruncatedS,
    regularTerms,periodRatTruncatedA,logarithmicTerms,periodRatTruncatedB,periodTermsBracket,
    periodRatBracket,periodTermsCoordinateX,periodRatCoordinateX,periodTermsJ_polynomial,map_ofNat]

theorem periodProductErrorTerms_polynomial (n : ℕ) :
    periodTermsPolynomial (periodProductErrorTerms n) = periodRatWeightProductError n := by
  simp [periodProductErrorTerms,periodRatWeightProductError,periodTermsLambda,periodRatLambda,
    periodTermsBracketMajorant,periodRatBracketMajorant,map_ofNat]

private def termsCommonDenominator : PeriodTerms → ℕ
  | [] => 1
  | t :: tail => Nat.lcm t.2.den (termsCommonDenominator tail)

private theorem termsCommonDenominator_pos (terms : PeriodTerms) :
    0 < termsCommonDenominator terms := by
  induction terms with
  | nil => exact Nat.one_pos
  | cons t tail ih => exact Nat.lcm_pos t.2.den_pos ih

private def scalePeriodTerms (r : ℚ) (terms : PeriodTerms) : PeriodTerms :=
  terms.map fun t => (t.1,r*t.2)

private theorem scalePeriodTerms_polynomial (r : ℚ) (terms : PeriodTerms) :
    periodTermsPolynomial (scalePeriodTerms r terms) = C r * periodTermsPolynomial terms := by
  induction terms with
  | nil => simp [scalePeriodTerms,periodTermsPolynomial]
  | cons t ts ih =>
    change periodTermPolynomial (t.1,r*t.2)+periodTermsPolynomial (scalePeriodTerms r ts) =
      C r * (periodTermPolynomial t+periodTermsPolynomial ts)
    rw [ih]
    simp only [periodTermPolynomial,map_mul]
    ring

private theorem termsCommonDenominator_cast_pos (terms : PeriodTerms) :
    (0:ℚ) < (termsCommonDenominator terms:ℚ) := by
  exact_mod_cast termsCommonDenominator_pos terms

private theorem termsCommonDenominator_dvd (terms : PeriodTerms) (t : PeriodTerm) (ht : t ∈ terms) :
    t.2.den ∣ termsCommonDenominator terms := by
  induction terms with
  | nil => cases ht
  | cons a as ih =>
    rcases List.mem_cons.mp ht with h | h
    · subst a
      exact Nat.dvd_lcm_left _ _
    · exact (ih h).trans (Nat.dvd_lcm_right _ _)

private def integerScaleTerms (terms : PeriodTerms) : PeriodTermsOver ℤ :=
  terms.map fun t => (t.1,t.2.num*((termsCommonDenominator terms/t.2.den:ℕ):ℤ))

private theorem integerScaleTerms_cast (terms : PeriodTerms) :
    periodTermsMap (Int.castRingHom ℚ) (integerScaleTerms terms) =
      scalePeriodTerms (termsCommonDenominator terms:ℚ) terms := by
  unfold periodTermsMap integerScaleTerms scalePeriodTerms
  rw [List.map_map]
  apply List.map_congr_left
  intro t ht
  have hd := termsCommonDenominator_dvd terms t ht
  have hD : (((termsCommonDenominator terms/t.2.den:ℕ):ℚ))*(t.2.den:ℚ) =
      (termsCommonDenominator terms:ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hd)
  have hden : (t.2.den:ℚ) ≠ 0 := by exact_mod_cast t.2.den_nz
  change (t.1,(Int.cast (t.2.num * Int.ofNat (termsCommonDenominator terms/t.2.den)) : ℚ)) =
    (t.1,(termsCommonDenominator terms:ℚ)*t.2)
  apply congrArg (Prod.mk t.1)
  push_cast
  calc
    _ = (termsCommonDenominator terms:ℚ)*((t.2.num:ℚ)/(t.2.den:ℚ)) := by
      field_simp [hden]
      linear_combination (t.2.num:ℚ)*hD
    _ = _ := by rw [t.2.num_div_den]

def periodIntegerSqrtFactor : PeriodTermsOver ℤ := integerScaleTerms sqrtTerms

def periodIntegerRegularFactor : PeriodTermsOver ℤ := integerScaleTerms regularTerms

def periodIntegerLogarithmicFactor : PeriodTermsOver ℤ := integerScaleTerms logarithmicTerms

def periodTruncatedBaseDenominator : ℚ :=
  (termsCommonDenominator sqrtTerms:ℚ)*
    (termsCommonDenominator regularTerms:ℚ)^2*(termsCommonDenominator logarithmicTerms:ℚ)^2

def periodIntegerBase : PeriodTermsOver ℤ :=
  periodIntegerSqrtFactor *ₜ periodTermsPow periodIntegerRegularFactor 2 *ₜ
    periodTermsPow periodIntegerLogarithmicFactor 2

theorem periodIntegerBase_polynomial :
    periodTermsPolynomial (periodTermsMap (Int.castRingHom ℚ) periodIntegerBase) =
      C periodTruncatedBaseDenominator *
        (periodRatTruncatedS*periodRatTruncatedA^2*periodRatTruncatedB^2) := by
  have hS : periodTermsPolynomial sqrtTerms = periodRatTruncatedS := by
    simp [sqrtTerms,periodRatTruncatedS]
  have hA : periodTermsPolynomial regularTerms = periodRatTruncatedA := by
    simp [regularTerms,periodRatTruncatedA]
  have hB : periodTermsPolynomial logarithmicTerms = periodRatTruncatedB := by
    simp [logarithmicTerms,periodRatTruncatedB,map_ofNat]
  simp only [periodIntegerBase,periodIntegerSqrtFactor,periodIntegerRegularFactor,
    periodIntegerLogarithmicFactor,periodTermsMul_map,periodTermsPow_map,integerScaleTerms_cast,
    periodTermsMul_polynomial,periodTermsPow_polynomial,scalePeriodTerms_polynomial,hS,hA,hB,
    periodTruncatedBaseDenominator,map_mul,map_pow]
  ring

def periodTruncatedInitialJDenominator : ℚ := (termsCommonDenominator (periodTermsJ 0):ℚ)

def periodIntegerInitialJ : PeriodTermsOver ℤ := integerScaleTerms (periodTermsJ 0)

theorem periodIntegerInitialJ_polynomial :
    periodTermsPolynomial (periodTermsMap (Int.castRingHom ℚ) periodIntegerInitialJ) =
      C periodTruncatedInitialJDenominator*periodRatJTruncated 0 := by
  rw [periodIntegerInitialJ,integerScaleTerms_cast,scalePeriodTerms_polynomial,
    periodTermsJ_polynomial,periodTruncatedInitialJDenominator]

end PersymmetricExtremals.Chains.SineContinuum
