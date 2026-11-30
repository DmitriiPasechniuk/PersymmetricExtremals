import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The three variables of the rational period polynomials. -/

namespace PersymmetricExtremals.Chains.SineContinuum

open MvPolynomial Real

abbrev PeriodRatPolynomial := MvPolynomial (Fin 3) ℚ

noncomputable def periodRatX : PeriodRatPolynomial := X 0
noncomputable def periodRatL : PeriodRatPolynomial := X 1
noncomputable def periodRatC : PeriodRatPolynomial := X 2

noncomputable def periodPolynomialEval (z ℓ : ℝ) : PeriodRatPolynomial →+* ℝ :=
  eval₂Hom (Rat.castHom ℝ) ![z,-log z,ℓ]

end PersymmetricExtremals.Chains.SineContinuum
