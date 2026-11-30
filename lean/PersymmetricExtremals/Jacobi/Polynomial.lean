import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Tactic

/-! The Jacobi family is realized by its terminating hypergeometric
series. Its normalized function is a finite polynomial;
termination, normalization and analyticity do not require a limiting or
zero-location hypothesis. The zeros and their asymptotic estimates
are treated separately.
Source: the classical Jacobi hypergeometric formula, DLMF 18.5.7.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Complex Set Polynomial
open scoped Nat Topology
set_option backward.isDefEq.respectTransparency false

/-- The Jacobi polynomial normalized to one at the right endpoint.
-/
def normalized (a b : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  ordinaryHypergeometric (-(n:ℂ)) (n+a+b+1) (a+1) ((1-x)/2)

/-- The terminating coefficients of the normalized Jacobi family.
-/
def coefficient (a b : ℂ) (n k : ℕ) : ℂ :=
  ordinaryHypergeometricCoefficient (-(n:ℂ)) (n+a+b+1) (a+1) k

/-- The finite normalized Jacobi polynomial over the complex coefficient field.
-/
def normalizedPolynomial (a b : ℂ) (n : ℕ) : Polynomial ℂ :=
  ∑ k∈Finset.range (n+1),C (coefficient a b n k)*((1-X)*C (1/2:ℂ))^k

/-- The Jacobi hypergeometric series terminates past degree `n`.
-/
theorem series_terminates (a b : ℂ) (n k : ℕ) (hk : n<k) :
    ordinaryHypergeometricSeries ℂ (-(n:ℂ)) (n+a+b+1) (a+1) k=0 := by
  apply ordinaryHypergeometricSeries_eq_zero_of_neg_nat (k := n)
  · exact Or.inl (by simp)
  · exact hk

/-- The normalized Jacobi function equals its finite hypergeometric sum at every complex point.
-/
theorem normalized_eq_sum (a b : ℂ) (n : ℕ) (x : ℂ) :
    normalized a b n x=∑ k∈Finset.range (n+1),coefficient a b n k*((1-x)/2)^k := by
  -- The series is finite everywhere, so no unit-disc restriction is hidden in this identity.
  rw [normalized,ordinaryHypergeometric_eq_tsum]
  simp only [smul_eq_mul]
  apply tsum_eq_sum
  intro k hk
  have hnk : n<k := by
    have hh : n+1≤k := by simpa only [Finset.mem_range,not_lt] using hk
    omega
  have hh := congrArg (fun f => f (fun _ => (1-x)/2)) (series_terminates a b n k hnk)
  rw [ordinaryHypergeometricSeries_apply_eq] at hh
  change coefficient a b n k*((1-x)/2)^k=0 at hh
  exact hh

/-- The normalized Jacobi function is the evaluation of the finite polynomial.
-/
theorem polynomial_eval (a b : ℂ) (n : ℕ) (x : ℂ) :
    (normalizedPolynomial a b n).eval x=normalized a b n x := by
  rw [normalized_eq_sum]
  simp only [normalizedPolynomial,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_sub,eval_one,eval_X]
  congr 1
  funext k
  ring

/-- The normalized Jacobi function is entire in its polynomial argument.
-/
theorem normalized_analytic (a b : ℂ) (n : ℕ) (x : ℂ) : AnalyticAt ℂ (normalized a b n) x := by
  have he : normalized a b n=fun z => (normalizedPolynomial a b n).eval z :=
    funext fun z => (polynomial_eval a b n z).symm
  rw [he]
  exact AnalyticOnNhd.eval_polynomial (normalizedPolynomial a b n) x (mem_univ x)

end
end PersymmetricExtremals.Jacobi
