import PersymmetricExtremals.Jacobi.EdgeAngles
import PersymmetricExtremals.Chains.Continuum.MatrixSpectrum
import PersymmetricExtremals.Chains.Continuum.FiniteSorting
import PersymmetricExtremals.Chains.Green.NormalizedSpectrum
import PersymmetricExtremals.Finite.OrderedBasis

namespace PersymmetricExtremals

open Chains Operators Continuum Matrix Real
open scoped BigOperators
noncomputable section

variable {β : ℝ} (hβ : -1 < β) {n : ℕ}

def edgeResolventValue (i : Fin n) : ℝ :=
  (1-(articleNodes β hβ n).value i)⁻¹ / (n:ℝ)^2

/-- The printed `γ_{k+1}`, including the zero extension beyond the matrix. -/
def edgeResolventSpectrum (n k : ℕ) : ℝ :=
  if h : k < n then edgeResolventValue hβ ⟨k,h⟩ else 0

theorem edgeResolventValue_pos (i : Fin n) : 0 < edgeResolventValue hβ i :=
  div_pos (inv_pos.mpr (sub_pos.mpr (articleNodes_interval hβ i).2))
    (pow_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)) 2)

theorem edgeResolventValue_antitone (hn : 0 < n) : StrictAnti (edgeResolventValue hβ (n := n)) := by
  intro i j hij
  apply div_lt_div_of_pos_right _ (pow_pos (Nat.cast_pos.mpr hn) 2)
  exact inv_strictAnti₀ (sub_pos.mpr (articleNodes_interval hβ i).2)
    (by linarith [(articleNodes β hβ n).strictAnti hij])

private theorem exists_closed_ordered_basis (J : closedFiber β hβ n) :
    ∃ B : SpectralBasis J.val.matrix, B.eigenvalues = (articleNodes β hβ n).value := by
  let B := SpectralBasis.ofHermitian J.val.matrix J.val.matrix_isHermitian
  let S := articleNodes β hβ n
  have he (k : Fin n) : ∃ i : Fin n, B.eigenvalues i = S.value k := by
    have h : S.value k ∈ spectrum ℝ J.val.matrix := by
      rw [closedFiber_spectrum hβ J]
      exact ⟨k, rfl⟩
    rw [J.val.matrix_isHermitian.spectrum_real_eq_range_eigenvalues] at h
    exact h
  choose e heq using he
  have hInj : Function.Injective e := by
    intro i j h
    apply S.strictAnti.injective
    rw [← heq i, ← heq j, h]
  let π₀ := Equiv.ofBijective e ⟨hInj, Finite.surjective_of_injective hInj⟩
  exact ⟨Finite.relabelBasis B π₀, funext heq⟩

private def closedGreenBasis (J : closedFiber β hβ n) :
    SpectralBasis J.val.normalizedGreen := by
  let B := Classical.choose (exists_closed_ordered_basis hβ J)
  have hB := Classical.choose_spec (exists_closed_ordered_basis hβ J)
  refine ⟨B.Q, edgeResolventValue hβ, B.transpose_mul, B.mul_transpose, ?_⟩
  have hz (i : Fin n) : 1-B.eigenvalues i ≠ 0 := by
    rw [hB]
    exact (sub_pos.mpr (articleNodes_interval hβ i).2).ne'
  have hs := SpectralCoordinates.coordinates_resolvent B hz
  change B.Q.transpose * J.val.normalizedGreen * B.Q = diagonal _
  rw [Jacobi.normalizedGreen, Matrix.mul_smul, Matrix.smul_mul]
  change ((n:ℝ)^2)⁻¹ • B.coordinates J.val.green = diagonal _
  rw [Jacobi.green, hs, hB]
  ext i j
  by_cases hij : i=j <;> simp [hij, edgeResolventValue, div_eq_mul_inv, mul_comm]

theorem closedFiber_sorted_resolvent (hn : 0 < n) (J : closedFiber β hβ n) :
    let hA : J.val.normalizedGreen.PosSemidef :=
      (closedFiber_resolvent_posDef hβ J).inv.posSemidef.smul (by positivity)
    (matrixSpectralData J.val.normalizedGreen hA).eigenvalue = edgeResolventSpectrum hβ n := by
  intro hA
  let a : Fin n → ℝ := edgeResolventValue hβ
  have ha (i : Fin n) : 0 ≤ a i := (edgeResolventValue_pos hβ i).le
  have he : J.val.normalizedGreen.charpoly = (diagonal a).charpoly := by
    rw [(closedGreenBasis hβ J).charpoly_factor, charpoly_diagonal]
    rfl
  rw [matrix_eigenvalue_eq_of_charpoly _ _ hA (posSemidef_diagonal_iff.mpr ha) he,
    diagonal_matrix_eigenvalue a ha]
  funext k
  exact spectralSorted_fin (edgeResolventValue_antitone hβ hn) (edgeResolventValue_pos hβ)
    Summable.of_finite k

theorem one_sub_node_half_angle (i : Fin n) :
    1 - (articleNodes β hβ n).value i = 2 * sin (edgeAngle hβ i/2)^2 := by
  rw [← (edgeAngle_properties hβ i).2]
  have hx := cos_two_mul (edgeAngle hβ i/2)
  rw [show 2*(edgeAngle hβ i/2) = edgeAngle hβ i by ring] at hx
  linarith [sin_sq_add_cos_sq (edgeAngle hβ i/2)]

theorem edgeResolvent_sin_formula (i : Fin n) :
    edgeResolventSpectrum hβ n i.val = 1/(2*(n:ℝ)^2*sin (edgeAngle hβ i/2)^2) := by
  simp only [edgeResolventSpectrum, dite_eq_left i.isLt, edgeResolventValue, Fin.eta,
    one_sub_node_half_angle hβ i, ← one_div, div_div]
  ring_nf

theorem edgeReference_ratio (k : ℕ) : edgeEigenvalue (k+1) / edgeEigenvalue 1 = 1/(2*(k:ℝ)+1)^2 := by
  unfold edgeEigenvalue
  push_cast
  norm_num only [Nat.cast_one]
  have h : 0 < 2*(k:ℝ)+1 := by positivity
  rw [show (k:ℝ)+1-1/2 = (2*(k:ℝ)+1)/2 by ring]
  field_simp [pi_ne_zero, h.ne']
  norm_num

end
end PersymmetricExtremals
