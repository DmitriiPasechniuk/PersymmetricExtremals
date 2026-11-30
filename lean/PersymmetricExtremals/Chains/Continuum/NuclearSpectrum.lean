import PersymmetricExtremals.Chains.Continuum.CompactEigenbasis

/-! Absolute summability follows from the operator's bound for a complete eigenbasis; it is not a
hypothesis attached to a model spectrum.
Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus. The
needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open scoped InnerProductSpace BigOperators
set_option backward.isDefEq.respectTransparency false

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A dual trace bound controls every finite sum of absolute eigenvalues.

The bound `(∑ i, |eig i|) ≤ C`.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem eigenframe_abs_sum_le {n : ℕ} {T : E →L[ℝ] E} {C : ℝ} (hT : TraceBound T C)
    {u : Fin n → E} (hu : Orthonormal ℝ u) {eig : Fin n → ℝ}
    (he : ∀ i, T (u i) = eig i • u i) : (∑ i, |eig i|) ≤ C := by
  classical
  let v : Fin n → E := fun i => if 0 ≤ eig i then u i else -u i
  have hv : Orthonormal ℝ v := hu.orthonormal_of_forall_eq_or_eq_neg (fun i => by
    dsimp [v]
    split_ifs <;> simp)
  have h := hT n u v hu hv
  have hi (i : Fin n) : inner ℝ (u i) (T (v i)) = |eig i| := by
    dsimp [v]
    split_ifs with h
    · rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hu.norm_eq_one]
      simp [abs_of_nonneg h]
    · rw [map_neg, he, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu.norm_eq_one]
      simp [abs_of_neg (lt_of_not_ge h)]
  simp only [hi] at h
  have hn : 0 ≤ ∑ i : Fin n, |eig i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  rw [abs_of_nonneg hn] at h
  exact h

/-- Absolute summability of the eigenvalues follows from the trace bound of the operator for a
complete eigenbasis.

Summability: `Summable (fun i => |eig i|) ∧ (∑' i, |eig i|) ≤ C`.

Source: Simon, Trace Ideals and Their Applications — nuclear/trace-class operator calculus.
-/
theorem eigenbasis_abs_summable {ι : Type*} (b : HilbertBasis ι ℝ E) {T : E →L[ℝ] E}
    {eig : ι → ℝ} (he : ∀ i, T (b i) = eig i • b i) {C : ℝ} (hT : TraceBound T C) :
    Summable (fun i => |eig i|) ∧ (∑' i, |eig i|) ≤ C := by
  classical
  have hb (s : Finset ι) : (∑ i ∈ s, |eig i|) ≤ C := by
    let e := s.equivFin
    let f : Fin s.card → ι := fun i => (e.symm i : ι)
    have hf : Function.Injective f := fun i j h => e.symm.injective (Subtype.ext h)
    have hu := b.orthonormal.comp f hf
    have h := eigenframe_abs_sum_le hT hu (fun i => he (f i))
    change (∑ i : Fin s.card, |eig (f i)|) ≤ C at h
    have hr : (∑ i : Fin s.card, |eig (f i)|) = ∑ i ∈ s, |eig i| := by
      rw [← e.sum_comp (fun i => |eig (f i)|)]
      simp only [f, e.symm_apply_apply]
      have hz : s.attach = (Finset.univ : Finset s) := by ext; simp
      simpa only [hz] using s.sum_attach (fun i => |eig i|)
    rwa [hr] at h
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) hb,
    Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) hb⟩

variable [CompleteSpace E]

end
end PersymmetricExtremals.Chains.Continuum
