import PersymmetricExtremals.Bessel.Convergence

/-! The entire Bessel coefficients are expressed using the same rising
Pochhammer symbol as the Jacobi hypergeometric polynomial. Every
factor is nonzero throughout the admissible order range.
Source: the Gamma/Pochhammer identity in mathlib, DLMF 5.5.1 and 5.2.5.
-/
namespace PersymmetricExtremals.Bessel
noncomputable section
open Complex Polynomial
open scoped Nat
set_option backward.isDefEq.respectTransparency false

/-- The stated order range excludes every nonpositive-integer shifted-order pole.
-/
theorem shifted_order_not_neg_nat {a : ℂ} (ha : -1<a.re) (n : ℕ) : a+1≠-(n:ℂ) := by
  intro hn
  have hh := congrArg Complex.re hn
  simp only [add_re,one_re,neg_re,natCast_re] at hh
  have hp : (0:ℝ)≤n := Nat.cast_nonneg n
  linarith

/-- Every rising-order Pochhammer factor is nonzero in full admissible order range.
-/
theorem pochhammer_ne_zero {a : ℂ} (ha : -1<a.re) (n : ℕ) :
    (ascPochhammer ℂ n).eval (a+1)≠0 := by
  rw [← Gamma_add_nat_div_Gamma_eq (a+1) (shifted_order_not_neg_nat ha)]
  exact div_ne_zero (order_nonzero ha n).2
    (by simpa only [Nat.cast_zero,add_zero] using (order_nonzero ha 0).2)

/-- The normalized Bessel coefficient has the common Jacobi rising-factorial denominator.
-/
theorem coefficient_pochhammer {a : ℂ} (ha : -1<a.re) (n : ℕ) :
    coefficient a n=(-1/4:ℂ)^n/((n.factorial:ℂ)*(ascPochhammer ℂ n).eval (a+1)) := by
  -- The identity holds on the full order range, where no denominator vanishes.
  rw [coefficient_formula,← Gamma_add_nat_div_Gamma_eq (a+1) (shifted_order_not_neg_nat ha)]
  have hg : Gamma (a+1)≠0 := by simpa only [Nat.cast_zero,add_zero] using (order_nonzero ha 0).2
  field_simp [hg]

end
end PersymmetricExtremals.Bessel
