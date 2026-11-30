import PersymmetricExtremals.Chains.Packing.ArticleSpectrum
import PersymmetricExtremals.Packing.Mass
import PersymmetricExtremals.Chains.Continuum.SpectralPerturbation

namespace PersymmetricExtremals.Chains.Packing

open Continuum Operators MeasureTheory Matrix Real
open scoped BigOperators
noncomputable section

private theorem abs_sqrt_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |sqrt x - sqrt y| ≤ sqrt |x-y| := by
  have oneSide (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
      sqrt a - sqrt b ≤ sqrt (a-b) := by
    have hs := sqrt_le_sqrt hab
    have hm := mul_nonneg (sqrt_nonneg b) (sub_nonneg.mpr hs)
    have h : (sqrt a - sqrt b)^2 ≤ (sqrt (a-b))^2 := by
      rw [sq_sqrt (sub_nonneg.mpr hab)]
      nlinarith only [sq_sqrt (hb.trans hab), sq_sqrt hb, hm]
    exact le_of_sq_le_sq h (sqrt_nonneg _)
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (sqrt_le_sqrt h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact oneSide x y hy h
  · rw [abs_sub_comm (sqrt x), abs_sub_comm x,
      abs_of_nonneg (sub_nonneg.mpr (sqrt_le_sqrt h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact oneSide y x hx h

private theorem strictMono_representation_cast {n : ℕ} {g : ℝ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (h : A = B) (P : Representation A g)
    (hp : StrictMono P.point) : StrictMono (h ▸ P).point := by
  cases h
  exact hp

/-- Every positive separation gap can be realized with strictly ordered centers. -/
theorem exists_ordered_representation (n : ℕ) (J : Jacobi n) (hc : opNorm J.matrix < 1)
    (g : ℝ) (hg : 0 < g) : ∃ P : Representation J.green g, StrictMono P.point := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 0 < n
    · by_cases hir : J.Irreducible
      · exact ⟨irreducibleRepresentation J hn hc hir g, J.representationPoint_strictMono hn hc hir⟩
      obtain ⟨k,hk0,hkn,hkp⟩ : ∃ k, ∃ _ : 0 < k, ∃ _ : k < n, ¬0 < J.data.aSq k := by
        simpa only [Jacobi.Irreducible, not_forall, not_imp] using hir
      have hz : J.data.aSq k = 0 := le_antisymm (le_of_not_gt hkp) (J.coupling_nonneg k)
      obtain ⟨P,hP⟩ := ih k hkn (J.segment 0 k) (J.segment_contractive hc 0 k (by omega))
      obtain ⟨Q,hQ⟩ := ih (n-k) (by omega) (J.segment k (n-k)) (J.segment_contractive hc k (n-k) (by omega))
      let e := Operators.JacobiData.splitIndex n ⟨k,by omega⟩
      have he : J.green.submatrix e e = Matrix.fromBlocks (J.segment 0 k).green 0 0 (J.segment k (n-k)).green :=
        J.zero_edge_green hc k (by omega) hz
      let R := (P.combine Q hg.le).reindex e.symm
      have hmat : (Matrix.fromBlocks (J.segment 0 k).green 0 0 (J.segment k (n-k)).green).submatrix e.symm e.symm = J.green := by
        rw [← he, Matrix.submatrix_submatrix]
        ext i j
        simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply]
      refine ⟨hmat ▸ R, strictMono_representation_cast hmat R ?_⟩
      have hleft (i : Fin k) : (e (Sum.inl i)).val = i.val :=
        Operators.JacobiData.splitIndex_left n ⟨k,by omega⟩ i
      have hright (i : Fin (n-k)) : (e (Sum.inr i)).val = k+i.val :=
        Operators.JacobiData.splitIndex_right n ⟨k,by omega⟩ i
      have ordered (a b : Fin k ⊕ Fin (n-k)) (hab : (e a).val < (e b).val) :
          (P.combine Q hg.le).point a < (P.combine Q hg.le).point b := by
        cases a with
        | inl a =>
          cases b with
          | inl b =>
            rw [hleft a,hleft b] at hab
            exact hP hab
          | inr b =>
            change P.point a < Q.point b+P.separationShift Q
            linarith only [P.separationShift_le Q a b, (P.point_mem a).2, (Q.point_mem b).1, hg]
        | inr a =>
          cases b with
          | inl b =>
            rw [hright a,hleft b] at hab
            omega
          | inr b =>
            rw [hright a,hright b] at hab
            change Q.point a+P.separationShift Q < Q.point b+P.separationShift Q
            have h : a < b := by omega
            linarith only [hQ h]
      intro i j hij
      exact ordered (e.symm i) (e.symm j) (by simpa using hij)
    · have h : n = 0 := by omega
      subst n
      obtain ⟨P⟩ := exists_representation 0 J hc g hg.le
      exact ⟨P,fun i => i.elim0⟩

theorem separatedPacking_spectrum {n : ℕ} (J : Jacobi n) (hn : 0 < n)
    (hc : opNorm J.matrix < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ (gap : ℝ), 0 < gap ∧ gap = log (1+(n:ℝ)*PersymmetricExtremals.Packing.mass J/ε^2) ∧
      ∃ (P : Representation J.green gap), StrictMono P.point ∧ ∀ k : ℕ, |sqrt ((packedDensity P hn).eigenvalue k) -
        sqrt ((normalizedGreenData J hc).eigenvalue k)| ≤ 1/(n:ℝ) + ε := by
  obtain ⟨P₀⟩ := exists_representation n J hc 0 le_rfl
  let M := PersymmetricExtremals.Packing.mass J
  have hM : 0 < M := PersymmetricExtremals.Packing.mass_pos P₀ hn
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  let g := log (1+(n:ℝ)*M/ε^2)
  have hg : 0 < g := log_pos (lt_add_of_pos_right _ (by positivity))
  obtain ⟨P,hP⟩ := exists_ordered_representation n J hc g hg
  refine ⟨g,hg,rfl,P,hP,fun k => ?_⟩
  let w := Jacobi.atomicWeight J
  let D := atomicMatrixSpectralData w P.point
  let G := normalizedGreenData J hc
  have hpG : (Matrix.toEuclideanCLM (𝕜 := ℝ) J.normalizedGreen).IsPositive := by
    apply (ContinuousLinearMap.isPositive_toLinearMap_iff _).mp
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact Matrix.isPositive_toEuclideanLin_iff.mpr
      ((J.pencils_of_contractive hc).1.inv.posSemidef.smul (by positivity))
  have hpD : (Matrix.toEuclideanCLM (𝕜 := ℝ) (atomicMatrix w P.point)).IsPositive := by
    rw [atomicMatrix_operator]
    exact ContinuousLinearMap.isPositive_adjoint_comp_self _
  have hb := eigenvalue_l1_le_traceBound (isCompactOperator_of_locallyCompactSpace_dom _)
    (isCompactOperator_of_locallyCompactSpace_dom _) hpG hpD G D
    (PersymmetricExtremals.Packing.atomic_matrix_traceBound P hn)
  have hbound : exp (-g)*(n:ℝ)*M ≤ ε^2 := by
    have hp : 0 < 1+(n:ℝ)*M/ε^2 := by positivity
    change exp (-log (1+(n:ℝ)*M/ε^2))*(n:ℝ)*M ≤ ε^2
    rw [exp_neg, exp_log hp]
    have he : (1+(n:ℝ)*M/ε^2)⁻¹*(n:ℝ)*M = ((n:ℝ)*M)/(1+(n:ℝ)*M/ε^2) := by ring
    rw [he]
    apply (div_le_iff₀ hp).mpr
    have he' : ε^2 * (1+(n:ℝ)*M/ε^2) = ε^2 + (n:ℝ)*M := by
      field_simp [hε.ne']
    rw [he']
    exact le_add_of_nonneg_left (sq_nonneg ε)
  have hsum := (G.eigenvalue_summable.sub D.eigenvalue_summable).abs
  have hsingle : |D.eigenvalue k-G.eigenvalue k| ≤ ε^2 := by
    rw [abs_sub_comm]
    exact (hsum.le_tsum k (fun _ _ => abs_nonneg _)).trans (hb.trans hbound)
  have ha := (abs_sqrt_sub_le (D.eigenvalue_nonneg k) (G.eigenvalue_nonneg k)).trans
    ((sqrt_le_sqrt hsingle).trans_eq (sqrt_sq hε.le))
  exact (abs_sub_le _ (sqrt (D.eigenvalue k)) _).trans
    (add_le_add (packedDensity_spectrum_to_atoms P hn k) ha)

end
end PersymmetricExtremals.Chains.Packing
