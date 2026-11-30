import PersymmetricExtremals.Chains.Continuum.SpectralOrder

/-! The finite-codimension variational estimates below are proved directly
from the compact eigenbasis. They are used for interval cuts and
the spectral error of step-density approximation in the Weyl proof.
-/
namespace PersymmetricExtremals.String
noncomputable section
open Submodule Module PersymmetricExtremals.Chains.Continuum
open scoped InnerProductSpace BigOperators Classical
set_option backward.isDefEq.respectTransparency false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A quadratic bound on the common kernel of finitely many
continuous linear functionals bounds the corresponding sorted eigenvalue.
-/
theorem weyl_eigenvalue_le_of_constraints {T : E →L[ℝ] E} (D : PositiveSpectralData T)
    {ι : Type*} [Fintype ι] (φ : ι → E →L[ℝ] ℝ) {n : ℕ}
    (hn : Fintype.card ι≤n) {r : ℝ} (hr : 0≤r)
    (hbound : ∀ x : E,(∀ i,φ i x=0) → inner ℝ x (T x)≤r*‖x‖^2) :
    D.eigenvalue n≤r := by
  by_contra! hlt
  have hp : 0<D.eigenvalue n := hr.trans_lt hlt
  let s := spectralSelected D.summable (n+1)
  have hcard : s.card=n+1 := by
    cases h : spectralNext D.summable (spectralSelected D.summable n) with
    | none =>
      have hz : D.eigenvalue n=0 := by
        simp only [PositiveSpectralData.eigenvalue,spectralSorted,h,Option.elim_none]
      exact (hp.ne' hz).elim
    | some i =>
      dsimp only [s]
      rw [spectralSelected,h,Finset.card_insert_of_notMem (spectralNext_some D.summable h).1,
        spectralSelected_card_of_missing D.summable n (spectralNext_some D.summable h).1
          (spectralNext_some D.summable h).2.1]
  let S := span ℝ (Set.range (fun i : s => D.basis i))
  let F : S →ₗ[ℝ] (ι → ℝ) := LinearMap.pi
    (fun i => (φ i).toLinearMap.comp S.subtype)
  have hdimS : finrank ℝ S=n+1 := by
    change finrank ℝ (span ℝ (Set.range (D.basis ∘ (fun i : s => (i:D.Index)))))=n+1
    rw [finrank_span_eq_card (D.basis.orthonormal.linearIndependent.comp
      (fun i : s => (i:D.Index)) Subtype.coe_injective)]
    simpa only [Fintype.card_coe] using hcard
  have hdimF : finrank ℝ (ι → ℝ)≤n := by simpa only [Module.finrank_pi] using hn
  have hker : F.ker≠⊥ := by
    intro hz
    have h := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hz)
    rw [hdimS] at h
    omega
  obtain ⟨u,hu,hune⟩ := F.ker.ne_bot_iff.mp hker
  have hun : (u:E)≠0 := fun hz => hune (Subtype.ext hz)
  have hφ : ∀ i,φ i (u:E)=0 := fun i => congrFun (LinearMap.mem_ker.mp hu) i
  have hselected : ∀ i∉spectralSelected D.summable (n+1),inner ℝ (D.basis i) (u:E)=0 := by
    intro i hi
    apply span_induction (p := fun x _ => inner ℝ (D.basis i) x=0) _ _ _ _ u.property
    · rintro x ⟨j,rfl⟩
      exact D.basis.orthonormal.inner_eq_zero (fun he => hi (he ▸ j.property))
    · simp
    · intro x y hx hy hx' hy'
      simp [inner_add_right,hx',hy']
    · intro c x hx hx'
      simp [real_inner_smul_right,hx']
  have hlo := D.quadratic_ge_of_selected n (u:E) hselected
  have hhi := hbound (u:E) hφ
  have hnorm : 0<‖(u:E)‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hun)
  nlinarith

end
end PersymmetricExtremals.String
