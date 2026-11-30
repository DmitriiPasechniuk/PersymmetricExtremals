import PersymmetricExtremals.Jacobi.ShiftedPolynomial
import Mathlib.Algebra.Polynomial.Sequence

/-! The shifted real polynomials have their stated degrees throughout
alpha,beta>-1. They form a degree-graded polynomial sequence,
which supplies all lower-degree test polynomials for orthogonality.
Source: the terminating hypergeometric formula and `Polynomial.Sequence`.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Complex Polynomial Set
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

/-- The terminal Jacobi coefficient is nonzero in the full real parameter range.
-/
theorem coefficient_top_ne_zero {a b : ℝ} (ha : -1<a) (hb : -1<b) (n : ℕ) :
    coefficient (a:ℂ) (b:ℂ) n n≠0 := by
  -- Every cancellation is justified even in the exceptional alpha+beta parameter slices.
  by_cases hn : n=0
  · subst n
    simp [coefficient,ordinaryHypergeometricCoefficient]
  have h1 : (ascPochhammer ℂ n).eval (-(n:ℂ))≠0 := by
    intro hz
    obtain ⟨k,hk,he⟩ := ascPochhammer_eval_eq_zero_iff _ _ |>.mp hz
    have he : k=n := by exact_mod_cast (by simpa only [neg_neg] using he : (k:ℂ)=(n:ℂ))
    omega
  have h2 : (ascPochhammer ℂ n).eval ((n:ℂ)+(a:ℂ)+(b:ℂ)+1)≠0 := by
    intro hz
    obtain ⟨k,_,he⟩ := ascPochhammer_eval_eq_zero_iff _ _ |>.mp hz
    have h := congrArg Complex.re he
    simp only [natCast_re,neg_re,add_re,ofReal_re,one_re] at h
    have hnpos : (1:ℝ)≤n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hkpos : (0:ℝ)≤k := Nat.cast_nonneg k
    linarith
  unfold coefficient ordinaryHypergeometricCoefficient
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)) h1) h2)
    (inv_ne_zero (PersymmetricExtremals.Bessel.pochhammer_ne_zero (a := (a:ℂ)) (by simpa using ha) n))

/-- The top real shifted Jacobi coefficient is nonzero.
-/
theorem shiftedPolynomial_top_ne_zero {a b : ℝ} (ha : -1<a) (hb : -1<b) (n : ℕ) :
    (shiftedPolynomial a b n).coeff n≠0 := by
  rw [shiftedPolynomial_coeff]
  intro h
  apply coefficient_top_ne_zero ha hb n
  have he := Complex.conj_eq_iff_re.mp (coefficient_conj a b n n)
  rw [h,Complex.ofReal_zero] at he
  exact he.symm

/-- The shifted real Jacobi polynomial of index `n` has degree `n`.
-/
theorem shiftedPolynomial_natDegree {a b : ℝ} (ha : -1<a) (hb : -1<b) (n : ℕ) :
    (shiftedPolynomial a b n).natDegree=n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero ?_ (shiftedPolynomial_top_ne_zero ha hb n)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [shiftedPolynomial_coeff,coefficient_terminates _ _ hk,Complex.zero_re]

/-- The shifted real Jacobi polynomial is nonzero for every degree.
-/
theorem shiftedPolynomial_ne_zero {a b : ℝ} (ha : -1<a) (hb : -1<b) (n : ℕ) :
    shiftedPolynomial a b n≠0 := by
  intro h
  exact shiftedPolynomial_top_ne_zero ha hb n (by rw [h,coeff_zero])

/-- The shifted Jacobi family as a degree-graded polynomial sequence.
-/
def shiftedSequence (a b : ℝ) (ha : -1<a) (hb : -1<b) : Polynomial.Sequence ℝ where
  elems' := shiftedPolynomial a b
  degree_eq' n := by rw [degree_eq_natDegree (shiftedPolynomial_ne_zero ha hb n),shiftedPolynomial_natDegree ha hb]

/-- The shifted Jacobi polynomial obeys the exact real differential equation at every real argument.
-/
theorem shiftedPolynomial_equation_eval {a b : ℝ} (ha : -1<a) (n : ℕ) (t : ℝ) :
    let q := shiftedPolynomial a b n
    t*(1-t)*q.derivative.derivative.eval t+
      (a+1-(a+b+2)*t)*q.derivative.eval t+(n:ℝ)*(n+a+b+1)*q.eval t=0 := by
  have h := congrArg (fun q : Polynomial ℝ => q.eval t) (shiftedPolynomial_equation (b := b) ha n)
  simp only [eval_add,eval_sub,eval_mul,eval_X,eval_C,eval_zero] at h
  linear_combination h

end
end PersymmetricExtremals.Jacobi
