import PersymmetricExtremals.Operators.Jacobi.SpectralWeights
import PersymmetricExtremals.Chains.Finite.Basic
import PersymmetricExtremals.Chains.Green.Contractivity

/-! The isospectral fibre of a monic terminal polynomial: Jacobi matrices with this
characteristic polynomial, their spectrum, and the trace of the Green matrix.
-/

namespace PersymmetricExtremals.Finite
noncomputable section
open PersymmetricExtremals.Operators PersymmetricExtremals.Chains Polynomial Matrix
open scoped BigOperators

/-- The monic fibre of an arbitrary terminal polynomial, with positive couplings.
-/
def InFiber {N : ℕ} (J : Jacobi N) (p : ℝ[X]) : Prop :=
  J.Irreducible ∧ J.matrix.charpoly = p

/-- Matrices in the monic fibre, retaining the canonical finite coefficient extension.
-/
abbrev Fiber (N : ℕ) (p : ℝ[X]) := {J : Jacobi N // InFiber J p}

/-- Distinct real spectral nodes listed in decreasing order. -/
structure Nodes (N : ℕ) where
  /-- The roots, indexed in the descending order used by the article. -/
  value : Fin N → ℝ
  /-- Distinct roots in descending order. -/
  strictAnti : StrictAnti value

namespace Nodes
variable {N : ℕ} (S : Nodes N)

/-- The monic polynomial with these ordered nodes.
-/
def polynomial : ℝ[X] := ∏ i, (X - C (S.value i))

/-- Its value at the resolvent endpoint is strictly positive.
-/
theorem endpoint_pos (h : ∀ i, S.value i < 1) : 0 < S.polynomial.eval 1 := by
  simp only [polynomial, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_pos (fun i _ => sub_pos.mpr (h i))

/-- A member of this fibre has the prescribed spectrum.
-/
theorem spectrum_eq_of_charpoly {J : Jacobi N} (hJ : J.matrix.charpoly = S.polynomial) :
    spectrum ℝ J.matrix = Set.range S.value := by
  ext x
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hJ]
  simp only [Polynomial.IsRoot, polynomial, eval_prod, eval_sub, eval_X, eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
  constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, hi.symm⟩

theorem spectrum_eq {J : Jacobi N} (hJ : InFiber J S.polynomial) :
    spectrum ℝ J.matrix = Set.range S.value := S.spectrum_eq_of_charpoly hJ.2

end Nodes

/-- The resolvent trace is the logarithmic derivative of any characteristic polynomial.
-/
theorem green_trace {N : ℕ} (J : Jacobi N) (hp : J.matrix.charpoly.eval 1 ≠ 0) :
    Matrix.trace J.green =
      J.matrix.charpoly.derivative.eval 1 / J.matrix.charpoly.eval 1 := by
  -- Use the spectral theorem and the polynomial logarithmic derivative for the same characteristic roots.
  let hM := J.matrix_isHermitian
  have hlog := hM.splits_charpoly.eval_derivative_div_eval_of_ne_zero hp
  rw [hM.roots_charpoly_eq_eigenvalues] at hlog
  have heigs (i : Fin N) : 1 - hM.eigenvalues i ≠ 0 := by
    intro hz
    have he : hM.eigenvalues i = 1 := by linarith
    have hr := Matrix.mem_spectrum_iff_isRoot_charpoly.mp (hM.eigenvalues_mem_spectrum_real i)
    exact hp (by simpa [Polynomial.IsRoot, he] using hr)
  rw [Jacobi.green, SpectralCoordinates.trace_resolvent (SpectralBasis.ofHermitian _ hM) heigs]
  simpa [Multiset.map_map, Function.comp_def, Finset.sum, one_div, SpectralBasis.ofHermitian]
    using hlog.symm

end
end PersymmetricExtremals.Finite
