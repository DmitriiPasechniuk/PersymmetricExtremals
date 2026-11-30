import PersymmetricExtremals.Chains.Continuum.CompactEigenbasis
import PersymmetricExtremals.Chains.Continuum.SpectralQuadratic
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

namespace PersymmetricExtremals.Chains.Continuum

open Module Module.End
open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A scalar upper bound on the real spectrum gives a quadratic estimate
  for every unit vector, by the complete compact eigenbasis. -/
theorem spectral_gap_quadratic (Q : E →L[ℝ] E) (hQ : IsCompactOperator Q)
    (hSym : Q.IsSymmetric) {σ s ε : ℝ}
    (hGap : ∀ t ∈ spectrum ℝ Q, σ-t≤(σ-t)^2/s+ε)
    (z : E) (hz : ‖z‖=1) :
    ⟪z,σ • z-Q z⟫_ℝ≤‖σ • z-Q z‖^2/s+ε := by
  obtain ⟨ι,b,e,he⟩ := exists_compact_eigenbasis Q hQ hSym
  let L : E →L[ℝ] E := σ • (1 : E →L[ℝ] E)-Q
  have hL (j : ι) : L (b j)=(σ-e j) • b j := by
    change σ • b j-Q (b j)=(σ-e j) • b j
    rw [he,sub_smul]
  have hL₂ (j : ι) : (L ∘L L) (b j)=(σ-e j)^2 • b j := by
    rw [ContinuousLinearMap.comp_apply,hL,map_smul,hL,smul_smul,pow_two]
  have hLSym : L.IsSymmetric := by
    intro x y
    change ⟪σ • x-Q x,y⟫_ℝ = ⟪x,σ • y-Q y⟫_ℝ
    have hxy : ⟪Q x,y⟫_ℝ=⟪x,Q y⟫_ℝ := hSym x y
    rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hxy]
  have hN : ⟪z,(L ∘L L) z⟫_ℝ=‖L z‖^2 := by
    have hSymm : ⟪L z,L z⟫_ℝ=⟪z,L (L z)⟫_ℝ := hLSym z (L z)
    rw [ContinuousLinearMap.comp_apply,← hSymm,real_inner_self_eq_norm_sq]
  have hOne : HasSum (fun j => ⟪b j,z⟫_ℝ^2) 1 := by
    simpa only [hz,one_pow] using basis_hasSum_sq b z
  have hLin := eigenbasis_quadratic_hasSum b L hL z
  have hQuad := eigenbasis_quadratic_hasSum b (L ∘L L) hL₂ z
  rw [hN] at hQuad
  have hSum := (hQuad.mul_left s⁻¹).add (hOne.mul_left ε)
  have hBounds (j : ι) : σ-e j≤(σ-e j)^2/s+ε := by
    have hEig : HasEigenvalue Q.toLinearMap (e j) := by
      exact hasEigenvalue_of_hasEigenvector ((hasEigenvector_iff).2
        ⟨mem_eigenspace_iff.2 (he j),b.orthonormal.ne_zero j⟩)
    apply hGap
    rw [ContinuousLinearMap.spectrum_eq]
    exact hEig.mem_spectrum
  have hp (j : ι) : (σ-e j)*⟪b j,z⟫_ℝ^2≤
      s⁻¹*((σ-e j)^2*⟪b j,z⟫_ℝ^2)+ε*⟪b j,z⟫_ℝ^2 := by
    have h := mul_le_mul_of_nonneg_right (hBounds j) (sq_nonneg ⟪b j,z⟫_ℝ)
    convert h using 1
    rw [div_eq_mul_inv]
    ring
  change ⟪z,L z⟫_ℝ≤‖L z‖^2/s+ε
  simpa only [mul_one,div_eq_mul_inv,mul_comm (s⁻¹)] using hasSum_le hp hLin hSum

end
end PersymmetricExtremals.Chains.Continuum
