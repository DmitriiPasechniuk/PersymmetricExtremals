import PersymmetricExtremals.Chains.StringMeasure.KernelPositiveLevels

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory Filter Set Module
open scoped InnerProductSpace Classical

noncomputable section

private theorem selected_index {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (D : PositiveSpectralData T) {n : ℕ}
    (hp : 0 < D.eigenvalue n) :
    ∃ i : D.Index, D.eig i = D.eigenvalue n ∧
      i ∉ spectralSelected D.summable n ∧ i ∈ spectralSelected D.summable (n+1) := by
  classical
  cases h : spectralNext D.summable (spectralSelected D.summable n) with
  | none => simp only [PositiveSpectralData.eigenvalue,spectralSorted,h,Option.elim_none,lt_irrefl] at hp
  | some i =>
    refine ⟨i,(spectralSorted_eq D.summable h).symm,(spectralNext_some D.summable h).1,?_⟩
    rw [spectralSelected,h]
    exact Finset.mem_insert_self _ _

theorem packingKernel_sorted_eigenvector (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (n : ℕ) :
    ∃ g : m.space, g ≠ 0 ∧ m.kernel g = m.eigenvalue n • g := by
  let D := m.featureSpectralData
  have hp : 0 < D.eigenvalue n := packingKernel_eigenvalue_pos m hm n
  obtain ⟨i,hi,_,_⟩ := selected_index D hp
  let u := D.basis i
  let A := m.evaluation
  let g := A u
  have hu : m.featureGram u = m.eigenvalue n • u := (D.equation i).trans (congrArg (· • u) hi)
  have hq : ‖g‖^2 = m.eigenvalue n := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪A u,A u⟫_ℝ = m.eigenvalue n
    rw [← A.adjoint_inner_right]
    change ⟪u,(A.adjoint ∘L A) u⟫_ℝ = m.eigenvalue n
    rw [m.evaluation_gram]
    exact (D.diagonal_eq i).trans hi
  refine ⟨g,?_,?_⟩
  · intro hg
    rw [hg,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hq
    exact hp.ne' hq.symm
  · change A ((A.adjoint ∘L A) u) = m.eigenvalue n • A u
    rw [m.evaluation_gram,hu,map_smul]

theorem packingKernel_tail_strict (m : PackingDensity) (hm : 0 < ∫ x, m.value x)
    (hc : HasCompactSupport m.value) (n : ℕ) : m.eigenvalue (n+1) < m.eigenvalue 0 := by
  let D := m.featureSpectralData
  have hle := D.eigenvalue_antitone (Nat.zero_le (n+1))
  apply lt_of_le_of_ne hle
  intro he
  obtain ⟨i,hi,_,his⟩ := selected_index D (n := 0) (packingKernel_eigenvalue_pos m hm 0)
  obtain ⟨j,hj,hjs,_⟩ := selected_index D (n := n+1) (packingKernel_eigenvalue_pos m hm (n+1))
  have hij : i ≠ j := fun h => hjs (h ▸ (spectralSelected_mono D.summable (by omega : 1 ≤ n+1) his))
  let S := Module.End.eigenspace m.featureGram.toLinearMap (m.eigenvalue 0)
  have hmu := packingKernel_eigenvalue_pos m hm 0
  obtain ⟨hfin,hdim⟩ := m.feature_eigenspace_dimension hmu.ne' hc
  let _ : FiniteDimensional ℝ S := hfin
  change Module.finrank ℝ S ≤ 1 at hdim
  let a : Fin 2 → D.Index := ![i,j]
  have ha : Function.Injective a := by
    intro k l h
    fin_cases k <;> fin_cases l <;> simp_all [a]
  let v (k : Fin 2) : S := ⟨D.basis (a k), Module.End.mem_eigenspace_iff.mpr (by
    have hk : D.eig (a k) = m.eigenvalue 0 := by
      fin_cases k
      · exact hi
      · exact hj.trans he
    change m.featureGram (D.basis (a k)) = m.eigenvalue 0 • D.basis (a k)
    rw [D.equation,hk])⟩
  have hlin : LinearIndependent ℝ v :=
    ((D.basis.orthonormal.comp a ha).linearIndependent : LinearIndependent ℝ
      (fun k => (v k : Continuum.FeatureSpace))).of_comp S.subtype
  have htwo := hlin.fintype_card_le_finrank
  simp only [Fintype.card_fin] at htwo
  omega

private theorem spectralSorted_contains_positive {ι : Type*} {a : ι → ℝ} (ha : Summable a)
    (h₀ : ∀ i, 0 ≤ a i) {i : ι} (hi : 0 < a i) : ∃ n, spectralSorted ha n = a i := by
  classical
  obtain ⟨N,hN⟩ := spectralSelected_exhausts ha h₀ hi
  induction N with
  | zero => simp [spectralSelected] at hN
  | succ N ih =>
    rw [spectralSelected] at hN
    cases hn : spectralNext ha (spectralSelected ha N) with
    | none => exact ih (by simpa only [hn] using hN)
    | some j =>
      rw [hn] at hN
      rcases Finset.mem_insert.mp hN with h | h
      · subst j
        exact ⟨N,spectralSorted_eq ha hn⟩
      · exact ih h

theorem packingKernel_eigenvalue_exhausts (m : PackingDensity) {g : m.space} (hg : g ≠ 0)
    {a : ℝ} (ha : a ≠ 0) (h : m.kernel g = a • g) : ∃ n, m.eigenvalue n = a := by
  let D := m.featureSpectralData
  let A := m.evaluation
  let u := A.adjoint g
  have hu : u ≠ 0 := by
    intro hzero
    have hz : A u = a • g := h
    rw [hzero,map_zero] at hz
    exact hg ((smul_eq_zero.1 hz.symm).resolve_left ha)
  have hEq : m.featureGram u = a • u := by
    rw [← m.evaluation_gram]
    change A.adjoint (m.kernel g) = a • A.adjoint g
    rw [h,map_smul]
  have hcoord : ∃ i, ⟪D.basis i,u⟫_ℝ ≠ 0 := by
    by_contra! hzero
    apply hu
    apply D.basis.repr.injective
    ext i
    simpa only [HilbertBasis.repr_apply_apply,map_zero,lp.coeFn_zero,Pi.zero_apply] using hzero i
  obtain ⟨i,hi⟩ := hcoord
  have hpos : m.featureGram.IsPositive := m.evaluation_gram ▸
    ContinuousLinearMap.isPositive_adjoint_comp_self m.evaluation
  have hsym := hpos.isSymmetric (D.basis i) u
  change ⟪m.featureGram (D.basis i),u⟫_ℝ =
    ⟪D.basis i,m.featureGram u⟫_ℝ at hsym
  rw [D.equation,hEq,real_inner_smul_left,real_inner_smul_right] at hsym
  have he : D.eig i = a := mul_right_cancel₀ hi hsym
  obtain ⟨n,hn⟩ := spectralSorted_contains_positive D.summable D.nonneg
    (lt_of_le_of_ne (D.nonneg i) (he.trans_ne ha).symm)
  exact ⟨n,hn.trans he⟩

end
end PersymmetricExtremals.Chains.StringMeasure
