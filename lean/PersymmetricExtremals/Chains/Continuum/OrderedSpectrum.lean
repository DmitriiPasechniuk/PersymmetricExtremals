import PersymmetricExtremals.Chains.Continuum.Eigenframe
import PersymmetricExtremals.Chains.Continuum.CompactEigenbasis

namespace PersymmetricExtremals.Chains.Continuum

open Real Set Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The positive threshold for an index is certified by an orthonormal family of
that many eigenvectors. Independent vectors in one eigenspace record multiplicity. -/
def spectrumThresholds (T : E →L[ℝ] E) (k : ℕ) : Set ℝ :=
  {r | r = 0 ∨ (0 ≤ r ∧ ∃ (v : Fin (k+1) → E) (a : Fin (k+1) → ℝ),
    Orthonormal ℝ v ∧ (∀ i, T (v i) = a i • v i) ∧ ∀ i, r ≤ a i)}

/-- Descending ordered eigenvalues, with zero padding. The first index is zero. -/
def orderedSpectrum (T : E →L[ℝ] E) (k : ℕ) : ℝ :=
  sSup (spectrumThresholds T k)

private theorem spectrumThresholds_nonempty (T : E →L[ℝ] E) (k : ℕ) :
    (spectrumThresholds T k).Nonempty := ⟨0, Or.inl rfl⟩

private theorem spectrumThresholds_bdd (T : E →L[ℝ] E) (k : ℕ) :
    BddAbove (spectrumThresholds T k) := by
  refine ⟨‖T‖, ?_⟩
  intro r hr
  rcases hr with rfl | ⟨_,v,a,hv,ha,hr⟩
  · exact norm_nonneg _
  · have he := T.le_opNorm (v 0)
    rw [ha 0, norm_smul, hv.norm_eq_one 0, mul_one, mul_one] at he
    exact (hr 0).trans ((le_norm_self _).trans he)

theorem orderedSpectrum_nonneg (T : E →L[ℝ] E) (k : ℕ) : 0 ≤ orderedSpectrum T k :=
  le_csSup (spectrumThresholds_bdd T k) (Or.inl rfl)

theorem orderedSpectrum_antitone (T : E →L[ℝ] E) : Antitone (orderedSpectrum T) := by
  intro i j hij
  change sSup (spectrumThresholds T j) ≤ sSup (spectrumThresholds T i)
  apply csSup_le (spectrumThresholds_nonempty T _)
  intro r hr
  apply le_csSup (spectrumThresholds_bdd T i)
  rcases hr with rfl | ⟨h,v,a,hv,ha,hr⟩
  · exact Or.inl rfl
  · let e : Fin (i+1) ↪ Fin (j+1) := Fin.castLEEmb (Nat.succ_le_succ hij)
    exact Or.inr ⟨h,v ∘ e,a ∘ e,hv.comp e e.injective,fun t => ha (e t),fun t => hr (e t)⟩

theorem orderedSpectrum_padding (T : E →L[ℝ] E) (k : ℕ) :
    orderedSpectrum T k = 0 ↔
      ¬ ∃ (v : Fin (k+1) → E) (a : Fin (k+1) → ℝ),
        Orthonormal ℝ v ∧ (∀ i, T (v i) = a i • v i) ∧ ∀ i, 0 < a i := by
  classical
  constructor
  · intro h ⟨v,a,hv,he,ha⟩
    let r := Finset.univ.inf' (Finset.univ_nonempty (α := Fin (k+1))) a
    have hr : 0 < r := (Finset.lt_inf'_iff _).mpr (fun i _ => ha i)
    have hle : r ≤ orderedSpectrum T k := le_csSup (spectrumThresholds_bdd T k)
      (Or.inr ⟨hr.le,v,a,hv,he,fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩)
    rw [h] at hle
    exact hr.not_ge hle
  · intro h
    apply le_antisymm _ (orderedSpectrum_nonneg T k)
    change sSup (spectrumThresholds T k) ≤ 0
    apply csSup_le (spectrumThresholds_nonempty T _)
    intro r hr
    rcases hr with rfl | ⟨_,v,a,hv,he,ha⟩
    · exact le_rfl
    · exact le_of_not_gt (fun hp => h ⟨v,a,hv,he,fun i => hp.trans_le (ha i)⟩)

theorem orderedSpectrum_eq_of_data {T : E →L[ℝ] E} (D : PositiveSpectralData T) :
    orderedSpectrum T = D.eigenvalue := by
  classical
  funext k
  apply le_antisymm
  · change sSup (spectrumThresholds T k) ≤ D.eigenvalue k
    apply csSup_le (spectrumThresholds_nonempty T k)
    intro r hr
    rcases hr with rfl | ⟨_,v,a,hv,he,ha⟩
    · exact D.eigenvalue_nonneg k
    · exact eigenvalue_ge_of_eigenframe D hv he ha k (by simp)
  · by_cases hp : 0 < D.eigenvalue k
    · let s := spectralSelected D.summable (k+1)
      have hcard : s.card = k+1 := by
        cases h : spectralNext D.summable (spectralSelected D.summable k) with
        | none =>
          have hz : D.eigenvalue k = 0 := by
            simp only [PositiveSpectralData.eigenvalue,spectralSorted,h,Option.elim_none]
          exact (hp.ne' hz).elim
        | some i =>
          dsimp [s]
          rw [spectralSelected,h,Finset.card_insert_of_notMem (spectralNext_some D.summable h).1,
            spectralSelected_card_of_missing D.summable k (spectralNext_some D.summable h).1
              (spectralNext_some D.summable h).2.1]
      let e : Fin (k+1) ≃ s := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
      let u (i : Fin (k+1)) := ((e i : s) : D.Index)
      have hu : Function.Injective u := Subtype.val_injective.comp e.injective
      exact le_csSup (spectrumThresholds_bdd T k)
        (Or.inr ⟨hp.le,D.basis ∘ u,D.eig ∘ u,D.basis.orthonormal.comp u hu,
          fun i => D.equation (u i),
          fun i => spectralSelected_ge_last D.summable D.nonneg k (e i).property⟩)
    · exact (le_of_not_gt hp).trans (orderedSpectrum_nonneg T k)

/-- Any set of at most `k` continuous linear constraints gives a min–max
upper bound when the quadratic estimate holds on their common kernel. -/
theorem orderedSpectrum_le_of_constraints {T : E →L[ℝ] E} {ι : Type*} [Fintype ι]
    (φ : ι → E →L[ℝ] ℝ) {k : ℕ} (hk : Fintype.card ι ≤ k) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x : E, (∀ i, φ i x = 0) → inner ℝ x (T x) ≤ r*‖x‖^2) :
    orderedSpectrum T k ≤ r := by
  change sSup (spectrumThresholds T k) ≤ r
  apply csSup_le (spectrumThresholds_nonempty T k)
  intro t ht
  rcases ht with rfl | ⟨_,v,a,hv,he,ha⟩
  · exact hr
  let S := Submodule.span ℝ (range v)
  let P : S →ₗ[ℝ] (ι → ℝ) := LinearMap.pi (fun i => (φ i).toLinearMap.comp S.subtype)
  have hd : Module.finrank ℝ S = k+1 := by
    simpa using finrank_span_eq_card hv.linearIndependent
  have hP : P.ker ≠ ⊥ := by
    intro hz
    have hh := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hz)
    rw [hd, Module.finrank_pi] at hh
    omega
  obtain ⟨x,hx,hne⟩ := P.ker.ne_bot_iff.mp hP
  have hxne : (x:E) ≠ 0 := fun hz => hne (Subtype.ext hz)
  have hb := eigenframe_span_lower hv T he ha (x:E) x.property
  have hc := h (x:E) (fun i => congrFun (LinearMap.mem_ker.mp hx) i)
  exact le_of_mul_le_mul_right (hb.trans hc) (sq_pos_of_pos (norm_pos_iff.mpr hxne))

variable [CompleteSpace E]

/-- For a compact symmetric operator the min–max bound is attained by
constraints coming from its eigenspaces above the ordered eigenvalue. -/
theorem orderedSpectrum_constraints (T : E →L[ℝ] E) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (k : ℕ) :
    ∃ v : Fin k → E, ∀ x : E, (∀ i, inner ℝ (v i) x = 0) →
      inner ℝ x (T x) ≤ orderedSpectrum T k * ‖x‖^2 := by
  classical
  obtain ⟨ι,b,a,ha⟩ := exists_compact_eigenbasis T hc hs
  let level := orderedSpectrum T k
  let s : Set ι := {i | level < a i}
  have hno (e : Fin (k+1) ↪ s) : False := by
    let u (j : Fin (k+1)) := (e j : ι)
    let r := Finset.univ.inf' (Finset.univ_nonempty (α := Fin (k+1))) (a ∘ u)
    have hlt : level < r := (Finset.lt_inf'_iff _).mpr (fun j _ => (e j).property)
    have hle : r ≤ orderedSpectrum T k := le_csSup (spectrumThresholds_bdd T k)
      (Or.inr ⟨(orderedSpectrum_nonneg T k).trans hlt.le, b ∘ u, a ∘ u,
        b.orthonormal.comp u (Subtype.val_injective.comp e.injective), fun j => ha (u j),
        fun j => Finset.inf'_le _ (Finset.mem_univ j)⟩)
    exact hlt.not_ge hle
  have hfin : s.Finite := by
    by_contra hz
    exact hno ((Fin.valEmbedding : Fin (k+1) ↪ ℕ).trans (Set.Infinite.natEmbedding s hz))
  let : Fintype s := hfin.fintype
  have hcard : Fintype.card s ≤ k := by
    by_contra! hz
    have hle : Fintype.card (Fin (k+1)) ≤ Fintype.card s := by simpa using hz
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
    exact hno e
  have hcfin : Fintype.card s ≤ Fintype.card (Fin k) := by rwa [Fintype.card_fin]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcfin
  let v : Fin k → E := fun j => if h : ∃ i : s, e i = j then b h.choose else 0
  have hv (i : s) : v (e i) = b i := by
    have h : ∃ t : s, e t = e i := ⟨i,rfl⟩
    simp only [v]
    rw [dite_eq_left h, e.injective h.choose_spec]
  refine ⟨v,fun x hx => ?_⟩
  apply hasSum_le _ (eigenbasis_quadratic_hasSum b T ha x) ((basis_hasSum_sq b x).mul_left level)
  intro i
  by_cases hi : i ∈ s
  · have h := hx (e ⟨i,hi⟩)
    rw [hv] at h
    change inner ℝ (b i) x = 0 at h
    simp [h]
  · exact mul_le_mul_of_nonneg_right (le_of_not_gt hi) (sq_nonneg _)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem orderedSpectrum_gram_le (B : E →L[ℝ] F) (k : ℕ) :
    orderedSpectrum (B.adjoint ∘L B) k ≤ orderedSpectrum (B ∘L B.adjoint) k := by
  change sSup (spectrumThresholds (B.adjoint ∘L B) k) ≤ orderedSpectrum (B ∘L B.adjoint) k
  apply csSup_le (spectrumThresholds_nonempty (B.adjoint ∘L B) k)
  intro r hr
  rcases hr with rfl | ⟨hr,v,a,hv,he,ha⟩
  · exact orderedSpectrum_nonneg _ _
  by_cases h : r = 0
  · rw [h]
    exact orderedSpectrum_nonneg _ _
  have hp (i) : 0 < a i := (lt_of_le_of_ne hr (Ne.symm h)).trans_le (ha i)
  let u i := (sqrt (a i))⁻¹ • B (v i)
  have hi (i j) : inner ℝ (B (v i)) (B (v j)) = a j * inner ℝ (v i) (v j) := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change inner ℝ (v i) ((B.adjoint ∘L B) (v j)) = _
    rw [he, real_inner_smul_right, mul_comm]
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℝ ((sqrt (a i))⁻¹ • B (v i)) ((sqrt (a j))⁻¹ • B (v j)) = _
    rw [real_inner_smul_left, real_inner_smul_right, hi]
    by_cases hij : i = j
    · subst j
      rw [real_inner_self_eq_norm_sq, hv.norm_eq_one]
      simp only [one_pow, mul_one, ite_true]
      have hs := sq_sqrt (hp i).le
      field_simp [(sqrt_pos.mpr (hp i)).ne']
      nlinarith only [hs]
    · rw [hv.inner_eq_zero hij]
      simp [hij]
  have hEq (i) : (B ∘L B.adjoint) (u i) = a i • u i := by
    change B (B.adjoint ((sqrt (a i))⁻¹ • B (v i))) = _
    rw [map_smul, map_smul,
      show B.adjoint (B (v i)) = a i • v i from he i, map_smul]
    dsimp [u]
    rw [smul_comm]
  exact le_csSup (spectrumThresholds_bdd _ _) (Or.inr ⟨hr,u,a,hu,hEq,ha⟩)

/-- The two Gram operators have the same positive eigenvalues and the same multiplicities. -/
theorem orderedSpectrum_gram (A : E →L[ℝ] F) :
    orderedSpectrum (A.adjoint ∘L A) = orderedSpectrum (A ∘L A.adjoint) := by
  funext k
  refine le_antisymm (orderedSpectrum_gram_le A k) ?_
  have h := orderedSpectrum_gram_le A.adjoint k
  simpa only [ContinuousLinearMap.adjoint_adjoint] using h

private theorem ordered_singular_value_le_add (A B : E →L[ℝ] F)
    (hcB : IsCompactOperator (B.adjoint ∘L B)) (k : ℕ) :
    sqrt (orderedSpectrum (A.adjoint ∘L A) k) ≤
      sqrt (orderedSpectrum (B.adjoint ∘L B) k) + ‖A-B‖ := by
  let b := orderedSpectrum (B.adjoint ∘L B) k
  let C := sqrt b + ‖A-B‖
  have hC : 0 ≤ C := add_nonneg (sqrt_nonneg _) (norm_nonneg _)
  obtain ⟨v,hv⟩ := orderedSpectrum_constraints _ hcB
    (ContinuousLinearMap.isPositive_adjoint_comp_self B).isSymmetric k
  have h : orderedSpectrum (A.adjoint ∘L A) k ≤ C^2 :=
    orderedSpectrum_le_of_constraints (T := A.adjoint ∘L A) (k := k)
      (fun i => innerSL ℝ (v i)) (by simp) (sq_nonneg C) (by
          intro x hx
          have hB := hv x hx
          change inner ℝ x (B.adjoint (B x)) ≤ b*‖x‖^2 at hB
          rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at hB
          have hu : ‖B x‖ ≤ sqrt b * ‖x‖ := by
            have h' := sqrt_le_sqrt hB
            rwa [sqrt_sq (norm_nonneg _), sqrt_mul (orderedSpectrum_nonneg _ _), sqrt_sq (norm_nonneg _)] at h'
          have hA : ‖A x‖ ≤ C * ‖x‖ := by
            calc
              ‖A x‖ = ‖B x + (A-B) x‖ := by simp [sub_eq_add_neg, add_left_comm]
              _ ≤ ‖B x‖ + ‖(A-B) x‖ := norm_add_le _ _
              _ ≤ sqrt b * ‖x‖ + ‖A-B‖ * ‖x‖ := add_le_add hu ((A-B).le_opNorm x)
              _ = _ := (add_mul _ _ _).symm
          change inner ℝ x (A.adjoint (A x)) ≤ _
          rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) hA 2)
  simpa only [sqrt_sq hC] using sqrt_le_sqrt h

theorem ordered_singular_value_difference (A B : E →L[ℝ] F)
    (hcA : IsCompactOperator (A.adjoint ∘L A)) (hcB : IsCompactOperator (B.adjoint ∘L B)) (k : ℕ) :
    |sqrt (orderedSpectrum (A.adjoint ∘L A) k) - sqrt (orderedSpectrum (B.adjoint ∘L B) k)| ≤
      ‖A-B‖ := by
  have h₁ := ordered_singular_value_le_add A B hcB k
  have h₂ := ordered_singular_value_le_add B A hcA k
  rw [norm_sub_rev] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end PersymmetricExtremals.Chains.Continuum
