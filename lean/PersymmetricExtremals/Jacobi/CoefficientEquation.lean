import PersymmetricExtremals.Jacobi.Real

/-! The terminating hypergeometric coefficients satisfy
the Jacobi recurrence, including their terminal and zero terms.
Source: DLMF 18.5.7 and the rising Pochhammer evaluation recurrence.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Complex Polynomial
open scoped Nat
set_option backward.isDefEq.respectTransparency false

/-- Every Jacobi coefficient beyond the degree is zero.
-/
theorem coefficient_terminates (a b : ℂ) {n k : ℕ} (hk : n<k) : coefficient a b n k=0 := by
  have h := congrArg (fun f => f (fun _ => (1:ℂ))) (series_terminates a b n k hk)
  simpa only [coefficient,ordinaryHypergeometricSeries_apply_eq,one_pow,smul_eq_mul,mul_one,
    zero_apply] using h

/-- The Jacobi hypergeometric coefficients satisfy their full differential-equation recurrence.
-/
theorem coefficient_equation {a b : ℂ} (ha : -1<a.re) (n k : ℕ) :
    (k+1:ℂ)*(a+1+k)*coefficient a b n (k+1)=
      (k-n:ℂ)*(n+a+b+1+k)*coefficient a b n k := by
  -- This identity also holds at k=n and beyond the terminal degree.
  have hP := PersymmetricExtremals.Bessel.pochhammer_ne_zero ha k
  have hshift := (PersymmetricExtremals.Bessel.order_nonzero ha k).1
  have hfac : (k.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk : (k:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero k
  unfold coefficient ordinaryHypergeometricCoefficient
  rw [ascPochhammer_succ_eval,ascPochhammer_succ_eval,ascPochhammer_succ_eval,Nat.factorial_succ]
  push_cast
  field_simp [hP,hshift,hfac,hk]
  ring

/-- The real parts of the Jacobi coefficients satisfy the real Jacobi recurrence.
-/
theorem real_coefficient_equation {a b : ℝ} (ha : -1<a) (n k : ℕ) :
    (k+1:ℝ)*(a+1+k)*(coefficient (a:ℂ) (b:ℂ) n (k+1)).re=
      (k-n:ℝ)*(n+a+b+1+k)*(coefficient (a:ℂ) (b:ℂ) n k).re := by
  have h := congrArg Complex.re (coefficient_equation (a := (a:ℂ)) (b := (b:ℂ)) (by simpa using ha) n k)
  simpa [Complex.mul_re] using h

end
end PersymmetricExtremals.Jacobi
