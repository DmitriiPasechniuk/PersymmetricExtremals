import PersymmetricExtremals.Basic
import PersymmetricExtremals.Finite.ConstantDiagonal
import PersymmetricExtremals.Finite.Criticality
import PersymmetricExtremals.Jacobi.FiniteTrace
import PersymmetricExtremals.Jacobi.StandardPolynomial

namespace PersymmetricExtremals

open Chains PersymmetricExtremals.Finite
open scoped BigOperators

noncomputable section

/-- The zeros of the article's Jacobi polynomial in decreasing order. -/
def articleNodes (β : ℝ) (hβ : -1 < β) (n : ℕ) : Nodes n :=
  Jacobi.nodes (-1 / 2) β (by norm_num) hβ n

theorem articleNodes_interval {β : ℝ} (hβ : -1 < β) {n : ℕ} (i : Fin n) :
    (articleNodes β hβ n).value i ∈ Set.Ioo (-1) 1 :=
  Jacobi.nodes_interval _ hβ i

/-- The positive fibre on the zeros of the article's Jacobi polynomial. -/
abbrev positiveFiber (β : ℝ) (hβ : -1 < β) (n : ℕ) :=
  Fiber n (articleNodes β hβ n).polynomial

/-- The nonnegative fibre on the same nodes, including chains with zero links. -/
abbrev closedFiber (β : ℝ) (hβ : -1 < β) (n : ℕ) :=
  { J : Chains.Jacobi n // J.matrix.charpoly = (articleNodes β hβ n).polynomial }

/-- The normalized trace in (1.1). -/
def normalizedTrace {n : ℕ} (J : Chains.Jacobi n) : ℝ :=
  Matrix.trace J.green / (n : ℝ)^2

/-- The Jacobi fibre is nonempty in every size. -/
theorem positiveFiber_nonempty {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    Nonempty (positiveFiber β hβ n) :=
  ⟨⟨Jacobi.standardChain _ _ (by norm_num) hβ n,
    Jacobi.standardChain_inFiber (by norm_num) hβ n⟩⟩

theorem closedFiber_nonempty {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    Nonempty (closedFiber β hβ n) := by
  obtain ⟨J⟩ := positiveFiber_nonempty hβ n
  exact ⟨⟨J.val, J.property.2⟩⟩

theorem closedFiber_spectrum {β : ℝ} (hβ : -1 < β) {n : ℕ}
    (J : closedFiber β hβ n) :
    spectrum ℝ J.val.matrix = Set.range (articleNodes β hβ n).value :=
  (articleNodes β hβ n).spectrum_eq_of_charpoly J.property

theorem closedFiber_resolvent_posDef {β : ℝ} (hβ : -1 < β) {n : ℕ}
    (J : closedFiber β hβ n) : (1 - J.val.matrix).PosDef := by
  have h := J.val.affine_posDef 1 (-1) fun x hx => by
    rw [closedFiber_spectrum hβ J] at hx
    obtain ⟨i, rfl⟩ := hx
    linarith [(articleNodes_interval hβ i).2]
  simpa [Matrix.scalar, sub_eq_add_neg] using h

theorem nodes_roots {n : ℕ} (S : Nodes n) :
    S.polynomial.roots = (Finset.univ : Finset (Fin n)).val.map S.value := by
  have h : S.polynomial =
      (((Finset.univ : Finset (Fin n)).val.map S.value).map
        (fun z => Polynomial.X - Polynomial.C z)).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Polynomial.roots_multiset_prod_X_sub_C]

theorem closedFiber_trace_sum {β : ℝ} (hβ : -1 < β) {n : ℕ}
    (J : closedFiber β hβ n) :
    Matrix.trace J.val.green = ∑ i : Fin n, 1 / (1 - (articleNodes β hβ n).value i) := by
  let S := articleNodes β hβ n
  have hp : J.val.matrix.charpoly.eval 1 ≠ 0 := by
    rw [J.property]
    exact (S.endpoint_pos (fun i => (articleNodes_interval hβ i).2)).ne'
  rw [Finite.green_trace J.val hp,
    J.val.matrix_isHermitian.splits_charpoly.eval_derivative_div_eval_of_ne_zero hp,
    J.property, nodes_roots]
  simp only [Multiset.map_map, Function.comp_def, Finset.sum]

theorem closedFiber_trace {β : ℝ} (hβ : -1 < β) {n : ℕ} (J : closedFiber β hβ n) :
    Matrix.trace J.val.green = (n : ℝ) * (n + β + 1 / 2) := by
  have ha : (-1 : ℝ) < -1 / 2 := by norm_num
  rw [closedFiber_trace_sum hβ J]
  calc
    (∑ i : Fin n, 1 / (1 - (articleNodes β hβ n).value i)) =
        (1 / 2) * (∑ i : Fin n, 1 / Jacobi.shiftedRoots (-1 / 2) β ha hβ n i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change 1 / (1 - (1 - 2 * Jacobi.shiftedRoots (-1 / 2) β ha hβ n i)) = _
      ring_nf
    _ = _ := by rw [Jacobi.shifted_inverse_root_sum ha hβ]; ring

theorem closedFiber_normalizedTrace {β : ℝ} (hβ : -1 < β) {n : ℕ} (hn : 0 < n)
    (J : closedFiber β hβ n) : normalizedTrace J.val = ((n : ℝ) + β + 1 / 2) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [normalizedTrace, closedFiber_trace hβ J]
  field_simp

theorem closedFiber_shiftedSize_sq {β : ℝ} (hβ : -1 < β) {n : ℕ}
    (J : closedFiber β hβ n) :
    shiftedSize β n ^ 2 = Matrix.trace J.val.green + (β + 1 / 2)^2 / 4 := by
  rw [closedFiber_trace hβ J, shiftedSize]
  ring

theorem closedFiber_constant_diagonal_minimum {β : ℝ} (hβ : -1 < β) {n : ℕ} (hn : 0 < n)
    (J : closedFiber β hβ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsHermitian ∧ A.charpoly = J.val.green.charpoly ∧
      (∀ i, A i i = Matrix.trace J.val.green / n) ∧
      IsLeast {e : ℝ | ∃ B : Matrix (Fin n) (Fin n) ℝ, B.IsHermitian ∧
        B.charpoly = J.val.green.charpoly ∧ e = ∑ i, (B i i)^2}
        ((Matrix.trace J.val.green)^2 / n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨Q, _, hQ, hdiag⟩ := exists_orthogonal_constantDiagonal J.val.green
  let A := Q.transpose * J.val.green * Q
  have hg : J.val.green.IsHermitian :=
    (closedFiber_resolvent_posDef hβ J).isHermitian.inv
  have hA : A.IsHermitian := by
    have hg' : J.val.green.transpose = J.val.green := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hg.eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [A, Matrix.transpose_mul, hg', Matrix.mul_assoc]
  have hchar : A.charpoly = J.val.green.charpoly := by
    dsimp [A]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ, one_mul]
  have hdiag' (i : Fin n) : A i i = Matrix.trace J.val.green / (n : ℝ) := by
    simpa only [Fintype.card_fin] using hdiag i
  refine ⟨A, hA, hchar, hdiag', ⟨⟨A, hA, hchar, ?_⟩, ?_⟩⟩
  · simp only [hdiag', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rintro e ⟨B, _, hB, rfl⟩
    have htrace : B.trace = J.val.green.trace := by
      rw [Matrix.trace_eq_neg_charpoly_nextCoeff, hB, ← Matrix.trace_eq_neg_charpoly_nextCoeff]
    apply (div_le_iff₀ hn').mpr
    rw [← htrace, mul_comm]
    simpa [Matrix.trace] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => B i i)

/-- The persymmetric Jacobi matrix in the article, in size `n + 1`. -/
def persymmetricJacobi (β : ℝ) (hβ : -1 < β) (n : ℕ) : positiveFiber β hβ (n + 1) :=
  persymmetricFiber (articleNodes β hβ (n + 1))

end
end PersymmetricExtremals
