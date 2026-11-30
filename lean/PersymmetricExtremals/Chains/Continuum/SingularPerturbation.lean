import PersymmetricExtremals.String.WeylMinMax

namespace PersymmetricExtremals.Chains.Continuum

open Real
open scoped InnerProductSpace
noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem singular_value_le_add (A B : E →L[ℝ] F)
    (DA : PositiveSpectralData (A.adjoint ∘L A))
    (DB : PositiveSpectralData (B.adjoint ∘L B)) (k : ℕ) :
    sqrt (DA.eigenvalue k) ≤ sqrt (DB.eigenvalue k) + ‖A-B‖ := by
  classical
  let s := spectralSelected DB.summable k
  let constraints (i : s) : E →L[ℝ] ℝ := innerSL ℝ (DB.basis i)
  let C := sqrt (DB.eigenvalue k) + ‖A-B‖
  have hC : 0 ≤ C := add_nonneg (sqrt_nonneg _) (norm_nonneg _)
  have hcard : Fintype.card s ≤ k := by
    simpa only [Fintype.card_coe] using spectralSelected_card_le DB.summable k
  have h := String.weyl_eigenvalue_le_of_constraints DA constraints hcard (sq_nonneg C) (by
    intro x hx
    have hB := DB.quadratic_le_eigenvalue k x (fun i hi => hx ⟨i, hi⟩)
    change inner ℝ x (B.adjoint (B x)) ≤ _ at hB
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at hB
    have hu : ‖B x‖ ≤ sqrt (DB.eigenvalue k) * ‖x‖ := by
      have h' := sqrt_le_sqrt hB
      rwa [sqrt_sq (norm_nonneg _), sqrt_mul (DB.eigenvalue_nonneg _), sqrt_sq (norm_nonneg _)] at h'
    have hA : ‖A x‖ ≤ C * ‖x‖ := by
      calc
        ‖A x‖ = ‖B x + (A-B) x‖ := by simp [sub_eq_add_neg, add_left_comm]
        _ ≤ ‖B x‖ + ‖(A-B) x‖ := norm_add_le _ _
        _ ≤ sqrt (DB.eigenvalue k) * ‖x‖ + ‖A-B‖ * ‖x‖ :=
          add_le_add hu ((A-B).le_opNorm x)
        _ = _ := (add_mul _ _ _).symm
    change inner ℝ x (A.adjoint (A x)) ≤ _
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hA 2)
  simpa only [sqrt_sq hC] using sqrt_le_sqrt h

/-- The pointwise singular-value bound, including zero-padded indices, for
operators whose positive Gram spectra are summable. -/
theorem singular_value_difference (A B : E →L[ℝ] F)
    (DA : PositiveSpectralData (A.adjoint ∘L A))
    (DB : PositiveSpectralData (B.adjoint ∘L B)) (k : ℕ) :
    |sqrt (DA.eigenvalue k) - sqrt (DB.eigenvalue k)| ≤ ‖A-B‖ := by
  have h₁ := singular_value_le_add A B DA DB k
  have h₂ := singular_value_le_add B A DB DA k
  rw [norm_sub_rev] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem singular_value_difference_of_gram (A B : E →L[ℝ] F) {G H : E →L[ℝ] E}
    (hG : A.adjoint ∘L A = G) (hH : B.adjoint ∘L B = H)
    (DG : PositiveSpectralData G) (DH : PositiveSpectralData H) (k : ℕ) :
    |sqrt (DG.eigenvalue k) - sqrt (DH.eigenvalue k)| ≤ ‖A-B‖ := by
  subst G
  subst H
  exact singular_value_difference A B DG DH k

end
end PersymmetricExtremals.Chains.Continuum
