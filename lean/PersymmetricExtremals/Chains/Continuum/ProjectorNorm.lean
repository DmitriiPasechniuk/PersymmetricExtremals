import PersymmetricExtremals.Chains.Continuum.NuclearNorm

/-! The printed projector trace-norm formula for the exponential feature family.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open scoped InnerProductSpace BigOperators
set_option backward.isDefEq.respectTransparency false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact nuclear norm of every rank-one map, including zero vectors.

The identity `nuclearNorm (InnerProductSpace.rankOne ℝ a b) = ENNReal.ofReal (‖a‖ * ‖b‖)`.
-/
theorem nuclearNorm_rankOne (a b : E) :
    nuclearNorm (InnerProductSpace.rankOne ℝ a b) = ENNReal.ofReal (‖a‖ * ‖b‖) := by
  apply le_antisymm (nuclearNorm_le_of_traceBound (traceBound_rankOne a b))
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hua : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hna]
  have hub : ‖‖b‖⁻¹ • b‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hnb]
  let u : Fin 1 → E := fun _ => ‖a‖⁻¹ • a
  let v : Fin 1 → E := fun _ => ‖b‖⁻¹ • b
  have hu : Orthonormal ℝ u := orthonormal_subsingleton_iff.mpr (fun _ => hua)
  have hv : Orthonormal ℝ v := orthonormal_subsingleton_iff.mpr (fun _ => hub)
  have he : (∑ i, inner ℝ (u i) ((InnerProductSpace.rankOne ℝ a b) (v i))) = ‖a‖ * ‖b‖ := by
    simp only [Fin.sum_univ_one, u, v, InnerProductSpace.rankOne_apply,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [nuclearNorm]
  apply le_iSup_of_le 1
  apply le_iSup_of_le u
  apply le_iSup_of_le v
  apply le_iSup_of_le hu
  apply le_iSup_of_le hv
  rw [he, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

end
end PersymmetricExtremals.Chains.Continuum
