import PersymmetricExtremals.Chains.Packing.ArticleSampling
import PersymmetricExtremals.Chains.Continuum.PackingDensity

namespace PersymmetricExtremals.Chains.Packing

open Continuum Operators MeasureTheory Matrix Real Set
open scoped BigOperators
noncomputable section

variable {n : ℕ} {J : Chains.Jacobi n} {gap : ℝ}

def packedDensity (P : Representation J.green gap) (hn : 0 < n) : PackingDensity where
  value := P.density hn
  measurable := (P.blocks hn).closedDensity_measurable
  nonneg := (P.blocks hn).closedDensity_nonneg
  integrable := (P.blocks hn).closedDensity_integrable
  bounded := ⟨_, (P.blocks hn).closedDensity_bound⟩

theorem packedDensity_formula (P : Representation J.green gap) (hn : 0 < n) (x : ℝ) :
    (packedDensity P hn).value x =
      ∑ i : Fin n, (Icc (P.left i) (P.right i)).indicator (fun _ => (J.green i i/(n:ℝ))^2) x :=
  rfl

theorem packedDensity_integrals (P : Representation J.green gap) (hn : 0 < n) :
    let m := (packedDensity P hn).value
    (∫ x, m x) = J.green.trace / (n:ℝ)^2 ∧
    (∫ x, sqrt (m x)) = 1 ∧ (∫ x, m x^(3/2 : ℝ)) = J.energy / (n:ℝ)^3 := by
  refine ⟨?_, P.density_root_mass hn, P.density_energy hn⟩
  change (∫ x, (P.blocks hn).closedDensity x) = _
  rw [Blocks.closed_mass, Matrix.trace, Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => P.blocks_weight hn i)

def normalizedGreenData (J : Chains.Jacobi n) (hc : opNorm J.matrix < 1) :
    PositiveSpectralData (Matrix.toEuclideanCLM (𝕜 := ℝ) J.normalizedGreen) :=
  matrixSpectralData _ ((J.pencils_of_contractive hc).1.inv.posSemidef.smul (by positivity))

theorem packedDensity_spectrum_to_atoms (P : Representation J.green gap) (hn : 0 < n) (k : ℕ) :
    let μ := (packedDensity P hn).eigenvalue k
    let ell := (atomicMatrixSpectralData (Jacobi.atomicWeight J) P.point).eigenvalue k
    |sqrt μ - sqrt ell| ≤ 1/(n:ℝ) := by
  let w := Jacobi.atomicWeight J
  have hw (i : Fin n) : 0 ≤ w i := div_nonneg (P.diagonal_pos i).le (sq_nonneg _)
  have h := singular_value_difference_of_gram (sampleX P hn) (sampleZ P hn)
    (sampleX_gram P hn) (sampleZ_gram P hn) (packedDensity P hn).featureSpectralData
    (atomicSpectralData w P.point hw) k
  have h' := h.trans (sample_difference_bound P hn)
  rw [atomic_matrix_eigenvalue_eq _ _ hw] at h'
  exact h'

theorem articlePacking_atomicMatrix (J : Chains.Jacobi n) (hn : 0 < n)
    (hc : opNorm J.matrix < 1) (hir : J.Irreducible) :
    atomicMatrix (Jacobi.atomicWeight J) (articlePacking J hn hc hir).point = J.normalizedGreen := by
  let P := articlePacking J hn hc hir
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext i j
  change sqrt (J.green i i/(n:ℝ)^2) * sqrt (J.green j j/(n:ℝ)^2) *
    exp (-|J.representationPoint hn i - J.representationPoint hn j|) =
      ((n:ℝ)^2)⁻¹ * J.green i j
  rw [J.green_representation hn hc hir i j, sqrt_div (P.diagonal_pos i).le,
    sqrt_div (P.diagonal_pos j).le, sqrt_sq hnR.le, sqrt_mul (P.diagonal_pos i).le]
  field_simp [hnR.ne']

theorem articlePacking_spectrum (J : Chains.Jacobi n) (hn : 0 < n)
    (hc : opNorm J.matrix < 1) (hir : J.Irreducible) (k : ℕ) :
    let m := packedDensity (articlePacking J hn hc hir) hn
    |sqrt (m.eigenvalue k) - sqrt ((normalizedGreenData J hc).eigenvalue k)| ≤ 1/(n:ℝ) := by
  let P := articlePacking J hn hc hir
  have h := packedDensity_spectrum_to_atoms P hn k
  have hm := articlePacking_atomicMatrix J hn hc hir
  have hG : J.normalizedGreen.PosSemidef :=
    (J.pencils_of_contractive hc).1.inv.posSemidef.smul (by positivity)
  have hA : (atomicMatrix (Jacobi.atomicWeight J) P.point).PosSemidef := by
    rw [hm]
    exact hG
  have hs := matrix_eigenvalue_eq_of_charpoly
    (atomicMatrix (Jacobi.atomicWeight J) P.point) J.normalizedGreen hA hG
    (congrArg Matrix.charpoly hm)
  have he := eigenvalue_basis_independent (atomicMatrixSpectralData (Jacobi.atomicWeight J) P.point)
    (matrixSpectralData (atomicMatrix (Jacobi.atomicWeight J) P.point) hA)
  rw [he, hs] at h
  change |sqrt ((packedDensity P hn).eigenvalue k) -
    sqrt ((matrixSpectralData J.normalizedGreen hG).eigenvalue k)| ≤ 1/(n:ℝ)
  exact h

end
end PersymmetricExtremals.Chains.Packing
