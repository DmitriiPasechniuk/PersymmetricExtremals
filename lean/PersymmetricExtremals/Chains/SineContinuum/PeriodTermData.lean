import Mathlib.Data.Nat.Factorial.Basic

/-! Executable arithmetic shared by the small integer certificate modules. -/

namespace PersymmetricExtremals.Chains.SineContinuum

structure PeriodExponents where
  z : ℕ
  logZ : ℕ
  logTwo : ℕ
  deriving DecidableEq

abbrev PeriodTermsOver (R : Type*) := List (PeriodExponents × R)

def comparePeriodExponents (a b : PeriodExponents) : Ordering :=
  match compare a.z b.z with
  | .eq =>
    match compare a.logZ b.logZ with
    | .eq => compare a.logTwo b.logTwo
    | order => order
  | order => order

def mergePeriodTerms {R : Type*} [Add R] : ℕ → PeriodTermsOver R → PeriodTermsOver R → PeriodTermsOver R
  | 0, first, second => first ++ second
  | _+1, [], second => second
  | _+1, first, [] => first
  | fuel+1, a :: as, b :: bs =>
      if a.1=b.1 then (a.1,a.2+b.2) :: mergePeriodTerms fuel as bs
      else if comparePeriodExponents a.1 b.1 == .lt then a :: mergePeriodTerms fuel as (b::bs)
      else b :: mergePeriodTerms fuel (a::as) bs

def periodTermsAdd {R : Type*} [Add R] (first second : PeriodTermsOver R) : PeriodTermsOver R :=
  mergePeriodTerms (first.length+second.length) first second

def multiplyPeriodTerms {R : Type*} [Mul R] (a b : PeriodExponents × R) : PeriodExponents × R :=
  ({z:=a.1.z+b.1.z,logZ:=a.1.logZ+b.1.logZ,logTwo:=a.1.logTwo+b.1.logTwo},a.2*b.2)

def periodTermsMul {R : Type*} [Add R] [Mul R] : PeriodTermsOver R → PeriodTermsOver R → PeriodTermsOver R
  | [], _ => []
  | head :: tail, other =>
      periodTermsAdd (other.map (multiplyPeriodTerms head)) (periodTermsMul tail other)

def periodIntegerConstant (value : ℤ) : PeriodTermsOver ℤ :=
  [(⟨0,0,0⟩,value)]

def periodIntegerTermsFold : List (PeriodTermsOver ℤ) → PeriodTermsOver ℤ
  | [] => []
  | terms :: rest => periodTermsAdd terms (periodIntegerTermsFold rest)

def periodIntegerMomentDenominator (e : PeriodExponents) : ℕ :=
  (2*e.z+3)^(e.logZ+1)

def periodIntegerSingleMoment (D : ℕ) (term : PeriodExponents × ℤ) : ℤ :=
  term.2*(term.1.logZ.factorial:ℤ)*(2:ℤ)^(term.1.logZ+1)*
    ((D/periodIntegerMomentDenominator term.1:ℕ):ℤ)

def periodIntegerGroupedMoment (D b : ℕ) : PeriodTermsOver ℤ → ℤ
  | [] => 0
  | term :: rest => (if b=term.1.logTwo then periodIntegerSingleMoment D term else 0)+
      periodIntegerGroupedMoment D b rest

end PersymmetricExtremals.Chains.SineContinuum
