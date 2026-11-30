import PersymmetricExtremals.Chains.SineContinuum.PeriodTermData
import PersymmetricExtremals.Chains.SineContinuum.PeriodPolynomialVariables

/-! Executable rational coefficients with an interpretation as multivariate polynomials. -/

namespace PersymmetricExtremals.Chains.SineContinuum

open MvPolynomial

abbrev PeriodTerm := PeriodExponents × ℚ
abbrev PeriodTerms := PeriodTermsOver ℚ

def periodTermConstant (r : ℚ) : PeriodTerms := [({z:=0,logZ:=0,logTwo:=0},r)]
def periodTermZ : PeriodTerms := [({z:=1,logZ:=0,logTwo:=0},1)]
def periodTermLogZ : PeriodTerms := [({z:=0,logZ:=1,logTwo:=0},1)]
def periodTermLogTwo : PeriodTerms := [({z:=0,logZ:=0,logTwo:=1},1)]

def periodTermsNeg (terms : PeriodTerms) : PeriodTerms :=
  terms.map fun t => (t.1,-t.2)

def periodTermsSub (first second : PeriodTerms) : PeriodTerms :=
  periodTermsAdd first (periodTermsNeg second)

def periodTermsPow {R : Type*} [Add R] [Mul R] [One R] (terms : PeriodTermsOver R) :
    ℕ → PeriodTermsOver R
  | 0 => [({z:=0,logZ:=0,logTwo:=0},1)]
  | n+1 => periodTermsMul (periodTermsPow terms n) terms

def periodTermsSum (f : ℕ → PeriodTerms) : ℕ → PeriodTerms
  | 0 => []
  | k+1 => periodTermsAdd (periodTermsSum f k) (f k)

noncomputable def periodTermPolynomial (t : PeriodTerm) : PeriodRatPolynomial :=
  C t.2*periodRatX^t.1.z*periodRatL^t.1.logZ*periodRatC^t.1.logTwo

noncomputable def periodTermsPolynomial : PeriodTerms → PeriodRatPolynomial
  | [] => 0
  | head :: tail => periodTermPolynomial head+periodTermsPolynomial tail

@[simp] theorem periodTermConstant_polynomial (r : ℚ) :
    periodTermsPolynomial (periodTermConstant r) = C r := by simp [periodTermConstant,periodTermsPolynomial,periodTermPolynomial]

@[simp] theorem periodTermZ_polynomial : periodTermsPolynomial periodTermZ = periodRatX := by
  simp [periodTermZ,periodTermsPolynomial,periodTermPolynomial]

@[simp] theorem periodTermLogZ_polynomial : periodTermsPolynomial periodTermLogZ = periodRatL := by
  simp [periodTermLogZ,periodTermsPolynomial,periodTermPolynomial]

@[simp] theorem periodTermLogTwo_polynomial : periodTermsPolynomial periodTermLogTwo = periodRatC := by
  simp [periodTermLogTwo,periodTermsPolynomial,periodTermPolynomial]

private theorem periodTermsPolynomial_append (first second : PeriodTerms) :
    periodTermsPolynomial (first++second) = periodTermsPolynomial first+periodTermsPolynomial second := by
  induction first with
  | nil => simp [periodTermsPolynomial]
  | cons head tail ih => simp [periodTermsPolynomial,ih,add_assoc]

private theorem mergePeriodTerms_polynomial (fuel : ℕ) (first second : PeriodTerms) :
    periodTermsPolynomial (mergePeriodTerms fuel first second) =
      periodTermsPolynomial first+periodTermsPolynomial second := by
  induction fuel generalizing first second with
  | zero => exact periodTermsPolynomial_append first second
  | succ fuel ih =>
    cases first with
    | nil => simp [mergePeriodTerms,periodTermsPolynomial]
    | cons a as =>
      cases second with
      | nil => simp [mergePeriodTerms,periodTermsPolynomial]
      | cons b bs =>
        unfold mergePeriodTerms
        split
        · rename_i h
          simp only [periodTermsPolynomial,ih,periodTermPolynomial,map_add,h]
          ring
        · split
          · simp only [periodTermsPolynomial,ih]
            ring
          · simp only [periodTermsPolynomial,ih]
            ring

@[simp] theorem periodTermsAdd_polynomial (first second : PeriodTerms) :
    periodTermsPolynomial (periodTermsAdd first second) =
      periodTermsPolynomial first+periodTermsPolynomial second :=
  mergePeriodTerms_polynomial _ _ _

private theorem multiplyPeriodTerms_polynomial (a b : PeriodTerm) :
    periodTermPolynomial (multiplyPeriodTerms a b) = periodTermPolynomial a*periodTermPolynomial b := by
  simp only [multiplyPeriodTerms,periodTermPolynomial,pow_add,map_mul]
  ring

private theorem periodTermsMapMul_polynomial (a : PeriodTerm) (terms : PeriodTerms) :
    periodTermsPolynomial (terms.map (multiplyPeriodTerms a)) =
      periodTermPolynomial a*periodTermsPolynomial terms := by
  induction terms with
  | nil => simp [periodTermsPolynomial]
  | cons head tail ih =>
    simp only [List.map_cons,periodTermsPolynomial,multiplyPeriodTerms_polynomial,ih,mul_add]

@[simp] theorem periodTermsMul_polynomial (first second : PeriodTerms) :
    periodTermsPolynomial (periodTermsMul first second) =
      periodTermsPolynomial first*periodTermsPolynomial second := by
  induction first with
  | nil => simp [periodTermsMul,periodTermsPolynomial]
  | cons head tail ih =>
    simp only [periodTermsMul,periodTermsAdd_polynomial,periodTermsMapMul_polynomial,ih,
      periodTermsPolynomial,add_mul]

@[simp] theorem periodTermsNeg_polynomial (terms : PeriodTerms) :
    periodTermsPolynomial (periodTermsNeg terms) = -periodTermsPolynomial terms := by
  induction terms with
  | nil => simp [periodTermsNeg,periodTermsPolynomial]
  | cons head tail ih =>
    have hd : periodTermPolynomial (head.1,-head.2) = -periodTermPolynomial head := by
      simp [periodTermPolynomial]
    change periodTermPolynomial (head.1,-head.2)+periodTermsPolynomial (periodTermsNeg tail) =
      -(periodTermPolynomial head+periodTermsPolynomial tail)
    rw [hd,ih,neg_add]

@[simp] theorem periodTermsSub_polynomial (first second : PeriodTerms) :
    periodTermsPolynomial (periodTermsSub first second) =
      periodTermsPolynomial first-periodTermsPolynomial second := by
  simp [periodTermsSub,sub_eq_add_neg]

@[simp] theorem periodTermsPow_polynomial (terms : PeriodTerms) (n : ℕ) :
    periodTermsPolynomial (periodTermsPow terms n) = (periodTermsPolynomial terms)^n := by
  induction n with
  | zero => exact periodTermConstant_polynomial 1 |>.trans (by simp)
  | succ n ih => simp [periodTermsPow,ih,pow_succ]

@[simp] theorem periodTermsSum_polynomial (f : ℕ → PeriodTerms) (n : ℕ) :
    periodTermsPolynomial (periodTermsSum f n) =
      ∑ k ∈ Finset.range n, periodTermsPolynomial (f k) := by
  induction n with
  | zero => simp [periodTermsSum,periodTermsPolynomial]
  | succ n ih => simp [periodTermsSum,ih,Finset.sum_range_succ]

def periodTermsMap {R S : Type*} (f : R → S) (terms : PeriodTermsOver R) : PeriodTermsOver S :=
  terms.map fun t => (t.1,f t.2)

private theorem periodTermsMap_cons {R S : Type*} (f : R → S)
    (t : PeriodExponents × R) (ts : PeriodTermsOver R) :
    periodTermsMap f (t::ts) = (t.1,f t.2)::periodTermsMap f ts := rfl

private theorem mergePeriodTerms_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (fuel : ℕ) (first second : PeriodTermsOver R) :
    periodTermsMap f (mergePeriodTerms fuel first second) =
      mergePeriodTerms fuel (periodTermsMap f first) (periodTermsMap f second) := by
  induction fuel generalizing first second with
  | zero => simp [mergePeriodTerms,periodTermsMap]
  | succ fuel ih =>
    cases first with
    | nil => simp [mergePeriodTerms,periodTermsMap]
    | cons a as =>
      cases second with
      | nil => simp [mergePeriodTerms,periodTermsMap]
      | cons b bs =>
        rw [periodTermsMap_cons,periodTermsMap_cons]
        by_cases h : a.1=b.1
        · simp [mergePeriodTerms,h,periodTermsMap_cons,ih]
        · by_cases h' : comparePeriodExponents a.1 b.1 == .lt
          · simp [mergePeriodTerms,h,h',periodTermsMap_cons,ih]
          · simp [mergePeriodTerms,h,h',periodTermsMap_cons,ih]

theorem periodTermsAdd_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (first second : PeriodTermsOver R) :
    periodTermsMap f (periodTermsAdd first second) =
      periodTermsAdd (periodTermsMap f first) (periodTermsMap f second) := by
  unfold periodTermsAdd
  rw [mergePeriodTerms_map]
  simp only [periodTermsMap,List.length_map]

theorem periodTermsMul_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (first second : PeriodTermsOver R) :
    periodTermsMap f (periodTermsMul first second) =
      periodTermsMul (periodTermsMap f first) (periodTermsMap f second) := by
  induction first with
  | nil => rfl
  | cons a as ih =>
    rw [periodTermsMul,periodTermsAdd_map,ih]
    have hfirst : periodTermsMap f (a::as) = (a.1,f a.2)::periodTermsMap f as := rfl
    rw [hfirst,periodTermsMul]
    congr 1
    simp only [periodTermsMap,List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply,multiplyPeriodTerms,map_mul]

theorem periodTermsPow_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (terms : PeriodTermsOver R) (n : ℕ) :
    periodTermsMap f (periodTermsPow terms n) = periodTermsPow (periodTermsMap f terms) n := by
  induction n with
  | zero => simp [periodTermsMap,periodTermsPow]
  | succ n ih => simp only [periodTermsPow,periodTermsMul_map,ih]

end PersymmetricExtremals.Chains.SineContinuum
