import PersymmetricExtremals.Chains.Continuum.PositiveSpectrum
import Mathlib.LinearAlgebra.Dimension.Finite

namespace PersymmetricExtremals.Chains.Continuum

open Module InnerProductSpace
open scoped Classical InnerProductSpace

noncomputable section

/-- If an indexed sequence goes through every positive spectral entry once
and in strict order, it coincides with the list produced by spectral sorting. -/
theorem spectralSorted_of_positive_enumeration {ι : Type*} {a : ι → ℝ}
    (hs : Summable a) (index : ℕ → ι) (hdesc : StrictAnti (a ∘ index))
    (hpos : ∀ k, 0 < a (index k)) (hexhaust : ∀ i, 0 < a i → ∃ k, index k = i) :
    ∀ n, spectralSorted hs n = a (index n) := by
  have hinj : Function.Injective index := fun i j h => hdesc.injective (congrArg a h)
  let e : ℕ ↪ ι := ⟨index,hinj⟩
  have hnext (k : ℕ) (hk : spectralSelected hs k = (Finset.range k).map e) :
      spectralNext hs (spectralSelected hs k) = some (index k) := by
    have hkn : index k ∉ spectralSelected hs k := by
      rw [hk,Finset.mem_map]
      rintro ⟨i,hi,he⟩
      change index i = index k at he
      have hiEq : i = k := hinj he
      subst i
      exact (Nat.lt_irrefl k) (Finset.mem_range.mp hi)
    cases he : spectralNext hs (spectralSelected hs k) with
    | none => exact ((not_lt_of_ge (spectralNext_none hs he (index k) hkn)) (hpos k)).elim
    | some i =>
      have hi := spectralNext_some hs he
      obtain ⟨j,rfl⟩ := hexhaust i hi.2.1
      have hkje : k ≤ j := by
        by_contra! hj
        apply hi.1
        rw [hk]
        exact Finset.mem_map.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
      have hjk : j = k := by
        by_contra hne
        exact (not_lt_of_ge (hi.2.2 (index k) hkn)) (hdesc (lt_of_le_of_ne hkje (Ne.symm hne)))
      rw [hjk]
  have hsel (k : ℕ) : spectralSelected hs k = (Finset.range k).map e := by
    induction k with
    | zero => simp [spectralSelected]
    | succ k ih =>
      rw [spectralSelected,hnext k ih,ih,Finset.range_add_one,Finset.map_insert]
      rfl
  exact fun n => spectralSorted_eq hs (hnext n (hsel n))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {T : E →L[ℝ] E} (D : PositiveSpectralData T)

omit [CompleteSpace E] in
theorem PositiveSpectralData.index_of_eigenvector (hT : T.IsSymmetric) {r : ℝ} {v : E}
    (hv : v ≠ 0) (he : T v = r • v) : ∃ i : D.Index, D.eig i = r := by
  have hcoord : ∃ i, ⟪D.basis i,v⟫_ℝ ≠ 0 := by
    by_contra! h
    apply hv
    apply D.basis.repr.injective
    ext i
    simpa only [HilbertBasis.repr_apply_apply,map_zero,lp.coeFn_zero,Pi.zero_apply] using h i
  obtain ⟨i,hi⟩ := hcoord
  have h := hT (D.basis i) v
  change ⟪T (D.basis i),v⟫_ℝ = ⟪D.basis i,T v⟫_ℝ at h
  rw [D.equation,he,real_inner_smul_left,real_inner_smul_right] at h
  exact ⟨i,mul_right_cancel₀ hi h⟩

omit [CompleteSpace E] in
theorem PositiveSpectralData.index_unique {r : ℝ}
    (hfin : FiniteDimensional ℝ (End.eigenspace T.toLinearMap r))
    (hrank : Module.finrank ℝ (End.eigenspace T.toLinearMap r) ≤ 1)
    {i j : D.Index} (hi : D.eig i = r) (hj : D.eig j = r) : i = j := by
  by_contra hij
  let S := End.eigenspace T.toLinearMap r
  let : FiniteDimensional ℝ S := hfin
  let index : Fin 2 → D.Index := ![i,j]
  have hindex : Function.Injective index := by
    intro k l h
    fin_cases k <;> fin_cases l <;> simp_all [index]
  let v (k : Fin 2) : S :=
    ⟨D.basis (index k),End.mem_eigenspace_iff.mpr (by
      have he : D.eig (index k) = r := by
        fin_cases k
        · exact hi
        · exact hj
      change T (D.basis (index k)) = r • D.basis (index k)
      rw [D.equation,he])⟩
  have hv : LinearIndependent ℝ v :=
    ((D.basis.orthonormal.comp index hindex).linearIndependent :
      LinearIndependent ℝ fun k => (v k : E)).of_comp S.subtype
  have h := hv.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h
  change Module.finrank ℝ S ≤ 1 at hrank
  omega

end
end PersymmetricExtremals.Chains.Continuum
