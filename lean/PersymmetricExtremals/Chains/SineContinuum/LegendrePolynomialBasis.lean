import PersymmetricExtremals.Chains.SineContinuum.LegendrePolynomials
import Mathlib.Algebra.Polynomial.Sequence

/-! Every real polynomial is a finite linear combination of shifted Legendre polynomials.
Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Polynomial

/-- The shifted Legendre polynomials have degree equal to their index.

The identity `(shifted n).degree=n`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem shifted_degree (n : ℕ) : (shifted n).degree=n := by rw [shifted, degree_map_eq_of_injective (Int.cast_injective), degree_shiftedLegendre]

/-- The shifted Legendre polynomials as a polynomial sequence with exact degrees.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
def legendreSequence : Polynomial.Sequence ℝ where
  elems' := shifted
  degree_eq' := shifted_degree

/-- Every real polynomial is a finite linear combination of shifted Legendre polynomials,
via the general basis of a polynomial sequence in mathlib.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
def legendrePolynomialBasis : Module.Basis ℕ ℝ (Polynomial ℝ) :=
  legendreSequence.basis (fun n => isUnit_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr (legendreSequence.ne_zero n)))

/-- The identity `legendrePolynomialBasis n=shifted n`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem legendrePolynomialBasis_apply (n : ℕ) : legendrePolynomialBasis n=shifted n :=
  legendreSequence.basis_eq_self _ n

/-- The identity `Submodule.span ℝ (Set.range shifted)=⊤`.

Source: NIST Digital Library of Mathematical Functions, Chapter 18 — Legendre orthogonality,
Rodrigues formula and Sturm–Liouville equation.
-/
theorem shifted_span : Submodule.span ℝ (Set.range shifted)=⊤ := by
  have hf : (fun n => legendrePolynomialBasis n)=shifted := funext legendrePolynomialBasis_apply
  rw [← hf]
  exact legendrePolynomialBasis.span_eq

end
end PersymmetricExtremals.Chains.SineContinuum
