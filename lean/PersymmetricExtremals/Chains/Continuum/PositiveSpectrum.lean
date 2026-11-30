import PersymmetricExtremals.Chains.Continuum.SpectralSorting

/-! The article's sorted continuum spectrum, including multiplicities and zeros.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace BigOperators
set_option backward.isDefEq.respectTransparency false

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Complete spectral data. Existence is proved for positive compact trace-class operators
below.
-/
structure PositiveSpectralData (T : E →L[ℝ] E) where
  /-- Index type of the complete Hilbert eigenbasis. -/
  Index : Type u
  /-- Orthonormal complete eigenbasis of the operator. -/
  basis : HilbertBasis Index ℝ E
  /-- Nonnegative eigenvalue attached to each eigenbasis vector. -/
  eig : Index → ℝ
  /-- The operator acts on each basis vector by its stated eigenvalue. -/
  equation : ∀ i, T (basis i) = eig i • basis i
  /-- Nonnegativity of every eigenvalue, encoding operator positivity in this decomposition. -/
  nonneg : ∀ i, 0 ≤ eig i
  /-- Finite spectral sum, needed for trace and spectral-moment identities. -/
  summable : Summable eig

/-- A compact positive trace-class operator has positive spectral data. -/
theorem exists_positiveSpectralData (T : E →L[ℝ] E) (hc : IsCompactOperator T)
    (hp : T.IsPositive) (ht : IsTraceClass T) : Nonempty (PositiveSpectralData T) := by
  obtain ⟨ι,b,eig,he⟩ := exists_compact_eigenbasis T hc hp.isSymmetric
  have hn (i : ι) : 0 ≤ eig i := by
    have h := hp.re_inner_nonneg_right (b i)
    change 0 ≤ inner ℝ (b i) (T (b i)) at h
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one] at h
    simpa only [one_pow,mul_one] using h
  obtain ⟨hs,_⟩ := nuclearNorm_eigenbasis b T he ht
  have hs' : Summable eig := by simpa only [abs_of_nonneg (hn _)] using hs
  exact ⟨⟨ι,b,eig,he,hn,hs'⟩⟩

/-- A choice of positive spectral data for a compact positive trace-class operator.
-/
def positiveSpectralData (T : E →L[ℝ] E) (hc : IsCompactOperator T)
    (hp : T.IsPositive) (ht : IsTraceClass T) : PositiveSpectralData T :=
  Classical.choice (exists_positiveSpectralData T hc hp ht)

namespace PositiveSpectralData
variable {T : E →L[ℝ] E} (D : PositiveSpectralData T)

/-- The eigenvalues in decreasing order, with multiplicities and a zero tail. -/
def eigenvalue : ℕ → ℝ := spectralSorted D.summable

omit [CompleteSpace E] in
/-- The bound `0 ≤ D.eigenvalue n`. -/
theorem eigenvalue_nonneg (n : ℕ) : 0 ≤ D.eigenvalue n := spectralSorted_nonneg D.summable n

omit [CompleteSpace E] in
/-- Monotonicity in decreasing order: `Antitone D.eigenvalue`. -/
theorem eigenvalue_antitone : Antitone D.eigenvalue := spectralSorted_antitone D.summable

omit [CompleteSpace E] in
/-- Summability: `Summable D.eigenvalue`. -/
theorem eigenvalue_summable : Summable D.eigenvalue := spectralSorted_summable D.summable D.nonneg

omit [CompleteSpace E] in
/-- The identity `(∑' n, D.eigenvalue n) = ∑' i, D.eig i`. -/
theorem eigenvalue_tsum : (∑' n, D.eigenvalue n) = ∑' i, D.eig i :=
  spectralSorted_tsum D.summable D.nonneg

omit [CompleteSpace E] in
/-- The identity `inner ℝ (D.basis i) (T (D.basis i)) = D.eig i`. -/
theorem diagonal_eq (i : D.Index) : inner ℝ (D.basis i) (T (D.basis i)) = D.eig i := by
  rw [D.equation,real_inner_smul_right,real_inner_self_eq_norm_sq,D.basis.orthonormal.norm_eq_one]
  simp

end PositiveSpectralData

/-- The article's sorted continuum spectrum, including multiplicities and zeros. -/
def kernelSpectralData {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) :
    PositiveSpectralData (kernelOperator hm hn) :=
  positiveSpectralData _ (kernelOperator_isCompact hm hn) (kernelOperator_positive hm hn)
    (kernelOperator_isTraceClass hm hn)

/-- The sorted eigenvalues of the kernel operator of the density `m`. -/
def kernelEigenvalue {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) : ℕ → ℝ :=
  (kernelSpectralData hm hn).eigenvalue

end
end PersymmetricExtremals.Chains.Continuum
