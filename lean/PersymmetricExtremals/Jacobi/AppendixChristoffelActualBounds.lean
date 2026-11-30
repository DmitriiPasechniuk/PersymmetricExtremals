import PersymmetricExtremals.Jacobi.AppendixChristoffelCanonicalInput
import PersymmetricExtremals.Jacobi.AppendixOrthogonalizationUniform

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

theorem appendix_canonical_christoffel_bounds {β : ℝ} (hβ : -1<β) :
    AppendixCanonicalChristoffelBounds hβ := by
  obtain ⟨C,hC,hUniform⟩ := appendix_orthogonalization_uniform hβ
  apply appendix_canonical_christoffel_bounds_of_joint hβ hC
  intro n j hj
  have h := (hUniform n).2 j hj
  exact ⟨h.2.1.2,h.2.2.2.2⟩

/-- Both problems used in A.6 have the requisite local polynomial rates. -/
theorem appendix_christoffel_actual_polynomial_bounds {β : ℝ} (hβ : -1<β) (target : Bool) :
    AppendixChristoffelPolynomialBounds hβ target := by
  cases target
  · exact appendix_model_christoffel_polynomial_bounds hβ
  · exact appendix_canonical_christoffel_bounds hβ

theorem appendix_christoffel_degree_le_dimension {n m : ℕ}
    (hN : (3:ℝ)≤(n:ℝ)+1) (hm : (m:ℝ)≤((n:ℝ)+1)/2+1) : m≤n := by
  have h : (m:ℝ)<(n:ℝ)+1 := by linarith only [hm,hN]
  exact Nat.le_of_lt_succ (by exact_mod_cast h)

theorem appendix_christoffel_far_locations {β : ℝ} (hβ : -1<β) :
    ∃ D>0, ∀ n : ℕ,
      let N := (n:ℝ)+1
      (∀ target : Bool, 1-D/N^2≤(appendixChristoffelMeasure hβ n target).node 0) ∧
      ∀ i∉appendixChristoffelCentral hβ n,
        ∀ x∈Set.uIcc ((shiftedNodes hβ n).value i) ((articleNodes β hβ (n+1)).value i),
          x≤1/2+D/N^2 := by
  obtain ⟨C,hC,hNorm⟩ := appendix_christoffel_node_error hβ
  obtain ⟨A,hA,hTop⟩ := appendix_christoffel_top_locations hβ
  let D := max C A
  refine ⟨D,hC.trans_le (le_max_left _ _),?_⟩
  intro n N
  have hN : 0<N := by unfold N; positivity
  constructor
  · intro target
    have hD : 1-D/N^2≤1-A/N^2 := sub_le_sub_left
      (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) _
    cases target
    · exact hD.trans (hTop n).1
    · exact hD.trans (hTop n).2
  · intro i hi x hx
    have hκ : (1:ℝ)≤(appendixPairEdgeIndex i:ℝ) := by exact_mod_cast appendixPairEdgeIndex_pos i
    have hz : (shiftedNodes hβ n).value i<1/2 :=
      lt_of_not_ge fun h => hi ((appendix_mem_christoffel_central hβ).2 h)
    have hShift := (abs_sub_left_of_mem_uIcc hx).trans ((hNorm n i).trans
      (div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hN) (le_mul_of_one_le_right (sq_nonneg _) hκ)))
    have hX : x-(shiftedNodes hβ n).value i≤D/N^2 :=
      (le_abs_self (x-(shiftedNodes hβ n).value i)).trans
        (hShift.trans (div_le_div_of_nonneg_right (le_max_left C A) (sq_nonneg N)))
    linarith only [hX,hz]

end
end PersymmetricExtremals
