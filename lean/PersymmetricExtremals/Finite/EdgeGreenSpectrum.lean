import PersymmetricExtremals.Finite.ChebyshevEdge
import PersymmetricExtremals.Chains.Packing.ArticleSpectrum
import PersymmetricExtremals.Chains.Continuum.FiniteAntitoneSorting
import PersymmetricExtremals.Chains.Green.SpectralCoordinates

namespace PersymmetricExtremals

open Chains Operators Continuum Matrix Polynomial Set
open scoped BigOperators

noncomputable section

variable {n : ℕ} {J : Chains.Jacobi (n+1)} {ζ : Fin (n+1) → ℝ} {C₀ : ℝ}

private theorem chebyshevEdge_roots (h : ChebyshevEdgeAtOne J ζ C₀) :
    J.matrix.charpoly.roots=(Finset.univ : Finset (Fin (n+1))).val.map ζ := by
  have hprod : J.matrix.charpoly =
      (((Finset.univ : Finset (Fin (n+1))).val.map ζ).map (fun z => X-Polynomial.C z)).prod := by
    rw [h.2.2.1,Multiset.map_map]
    rfl
  rw [hprod,roots_multiset_prod_X_sub_C]

theorem ChebyshevEdgeAtOne.contractive (h : ChebyshevEdgeAtOne J ζ C₀) : opNorm J.matrix<1 := by
  have hs (x : ℝ) (hx : x∈spectrum ℝ J.matrix) : x∈Ioo (-1) 1 := by
    have hr := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hx
    have hm := (Polynomial.mem_roots J.matrix.charpoly_monic.ne_zero).2 hr
    rw [chebyshevEdge_roots h] at hm
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hm
    exact h.2.1 i
  apply J.contractive_of_pencils
  · have hD := J.affine_posDef 1 (-1) (fun x hx => by linarith [(hs x hx).2])
    simpa [Matrix.scalar,sub_eq_add_neg] using hD
  · have hD := J.affine_posDef 1 1 (fun x hx => by linarith [(hs x hx).1])
    simpa [Matrix.scalar] using hD

/-- The eigenvalues of the rescaled Green matrix, with the article's zero padding. -/
def finiteEdgeGamma {N : ℕ} (x : Fin N → ℝ) (k : ℕ) : ℝ :=
  if hk : k<N then (1-x ⟨k,hk⟩)⁻¹/(N:ℝ)^2 else 0

theorem ChebyshevEdgeAtOne.green_spectrum (h : ChebyshevEdgeAtOne J ζ C₀) :
    (Packing.normalizedGreenData J h.contractive).eigenvalue=finiteEdgeGamma ζ ∧
    normalizedTrace J=∑ k : Fin (n+1), (1-ζ k)⁻¹/((n:ℝ)+1)^2 := by
  let N := n+1
  let f (x : ℝ) := (1-x)⁻¹/(N:ℝ)^2
  let B := SpectralBasis.ofHermitian J.matrix J.matrix_isHermitian
  let a (i : Fin N) := f (ζ i)
  let b (i : Fin N) := f (B.eigenvalues i)
  let S : Multiset (Fin N) := (Finset.univ : Finset (Fin N)).val
  have hm : S.map B.eigenvalues = S.map ζ := by
    calc
      _ = J.matrix.charpoly.roots := by
        symm
        simpa [S,B,SpectralBasis.ofHermitian,Function.comp_def] using
          J.matrix_isHermitian.roots_charpoly_eq_eigenvalues
      _ = _ := chebyshevEdge_roots h
  have hz (i : Fin N) : 1-B.eigenvalues i≠0 := by
    have hmem : B.eigenvalues i ∈ S.map B.eigenvalues := Multiset.mem_map.mpr ⟨i,by simp [S],rfl⟩
    rw [hm] at hmem
    obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hmem
    exact (sub_pos.mpr (hj ▸ (h.2.1 j).2)).ne'
  have ha (i : Fin N) : 0<a i := by
    dsimp [a,f]
    exact div_pos (inv_pos.mpr (sub_pos.mpr (h.2.1 i).2)) (by positivity)
  have hm' : S.map b = S.map a := by
    simpa only [Multiset.map_map, Function.comp_def] using congrArg (Multiset.map f) hm
  let BG : SpectralBasis J.normalizedGreen := {
    Q := B.Q
    eigenvalues := b
    transpose_mul := B.transpose_mul
    mul_transpose := B.mul_transpose
    diagonalize := by
      rw [Chains.Jacobi.normalizedGreen,Matrix.mul_smul,Matrix.smul_mul]
      change ((N:ℝ)^2)⁻¹ • B.coordinates J.green = Matrix.diagonal b
      rw [Chains.Jacobi.green,SpectralCoordinates.coordinates_resolvent B hz]
      ext i j
      by_cases hij : i=j <;> simp [hij,b,f,div_eq_mul_inv,mul_comm] }
  have hChar : J.normalizedGreen.charpoly=(Matrix.diagonal a).charpoly := by
    rw [BG.charpoly_factor,Matrix.charpoly_diagonal]
    change (S.map (fun i => X-Polynomial.C (b i))).prod = (S.map (fun i => X-Polynomial.C (a i))).prod
    simpa only [Multiset.map_map,Function.comp_def] using congrArg
      (fun x : Multiset ℝ => (x.map (fun t => X-Polynomial.C t)).prod) hm'
  constructor
  · let hG : J.normalizedGreen.PosSemidef :=
      (J.pencils_of_contractive h.contractive).1.inv.posSemidef.smul (by positivity)
    let hp (i : Fin N) : 0≤a i := (ha i).le
    change (matrixSpectralData J.normalizedGreen hG).eigenvalue = _
    rw [matrix_eigenvalue_eq_of_charpoly _ _ hG (posSemidef_diagonal_iff.mpr hp) hChar,
      diagonal_matrix_eigenvalue a hp]
    funext k
    have hA : Antitone a := by
      intro i j hij
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (inv_le_inv₀ (sub_pos.mpr (h.2.1 j).2) (sub_pos.mpr (h.2.1 i).2)).2
        (sub_le_sub_left (h.1 hij) 1)
    exact spectralSorted_fin_antitone hA ha Summable.of_finite k
  · have hTrace : J.normalizedGreen.trace=∑ i : Fin N,b i := by
      rw [← SpectralCoordinates.coordinates_trace BG,show BG.coordinates J.normalizedGreen=Matrix.diagonal b from BG.diagonalize,
        Matrix.trace_diagonal]
    have hNorm : normalizedTrace J=J.normalizedGreen.trace := by
      rw [normalizedTrace,Chains.Jacobi.normalizedGreen,Matrix.trace_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]
    rw [hNorm,hTrace]
    have hs := congrArg Multiset.sum hm'
    change (∑ i : Fin N,b i)=(∑ i : Fin N,a i) at hs
    simpa only [a,f,N,Nat.cast_succ] using hs

end
end PersymmetricExtremals
