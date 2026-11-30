import PersymmetricExtremals.Jacobi.BesselScaling
import Mathlib.Analysis.Complex.RealDeriv

/-! The terminating hypergeometric polynomial is real on the real axis.
Its real restriction therefore detects complex polynomial zeros.
Source: the classical real rising-factorial Jacobi coefficients, DLMF 18.5.7.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Complex Polynomial
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

/-- Evaluation of every rising Pochhammer polynomial commutes with complex conjugation.
-/
theorem pochhammer_conj (z : ℂ) (k : ℕ) :
    conj ((ascPochhammer ℂ k).eval z)=(ascPochhammer ℂ k).eval (conj z) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [ascPochhammer_succ_eval,_root_.map_mul,_root_.map_add,ih,conj_natCast]

/-- Every normalized Jacobi coefficient for real parameters is real.
-/
theorem coefficient_conj (a b : ℝ) (n k : ℕ) :
    conj (coefficient (a:ℂ) (b:ℂ) n k)=coefficient (a:ℂ) (b:ℂ) n k := by
  unfold coefficient ordinaryHypergeometricCoefficient
  simp only [_root_.map_mul,_root_.map_inv₀,pochhammer_conj,_root_.map_neg,_root_.map_add,
    conj_natCast,conj_ofReal,_root_.map_one]

/-- The normalized Jacobi polynomial is real on the real axis.
-/
theorem normalized_conj (a b x : ℝ) (n : ℕ) :
    conj (normalized (a:ℂ) (b:ℂ) n (x:ℂ))=normalized (a:ℂ) (b:ℂ) n (x:ℂ) := by
  simp only [normalized_eq_sum,_root_.map_sum,_root_.map_mul,_root_.map_pow,
    coefficient_conj,_root_.map_div₀,_root_.map_sub,_root_.map_one,conj_ofReal,conj_ofNat]

/-- The real restriction of the normalized Jacobi polynomial.
-/
def realNormalized (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (normalized (a:ℂ) (b:ℂ) n (x:ℂ)).re

/-- A zero of the real restriction is a zero of the complex Jacobi polynomial, and conversely.
-/
theorem realNormalized_zero_iff (a b x : ℝ) (n : ℕ) :
    realNormalized a b n x=0 ↔ normalized (a:ℂ) (b:ℂ) n (x:ℂ)=0 := by
  have he : normalized (a:ℂ) (b:ℂ) n (x:ℂ)=(realNormalized a b n x:ℂ) :=
    (Complex.conj_eq_iff_re.mp (normalized_conj a b x n)).symm
  rw [he,Complex.ofReal_eq_zero]

/-- The real Jacobi restriction is continuous everywhere.
-/
theorem realNormalized_continuous (a b : ℝ) (n : ℕ) : Continuous (realNormalized a b n) := by
  have h : Continuous (normalized (a:ℂ) (b:ℂ) n) :=
    continuous_iff_continuousAt.mpr fun x => (normalized_analytic (a:ℂ) (b:ℂ) n x).continuousAt
  exact Complex.continuous_re.comp (h.comp Complex.continuous_ofReal)

end
end PersymmetricExtremals.Jacobi
