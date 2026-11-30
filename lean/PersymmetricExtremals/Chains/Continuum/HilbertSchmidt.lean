import PersymmetricExtremals.Chains.Continuum.GramCompact

/-! Both Gram products have the same trace, in arbitrary Hilbert bases.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

omit [CompleteSpace E] in
/-- The series identity `HasSum (fun i => inner ℝ (b i) x ^ 2) (‖x‖^2)`. -/
theorem basis_hasSum_sq {ι : Type*} (b : HilbertBasis ι ℝ E) (x : E) :
    HasSum (fun i => inner ℝ (b i) x ^ 2) (‖x‖^2) := by
  have h := b.hasSum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq] at h
  simpa only [real_inner_comm x (b _), ← pow_two] using h

/-- A basis-independent finite-frame bound for a Hilbert--Schmidt adjoint.

The bound `(∑ i, ‖A.adjoint (u i)‖^2) ≤ C`.
-/
theorem adjoint_frame_bound {ι : Type*} (b : HilbertBasis ι ℝ E) (A : E →L[ℝ] F)
    {C : ℝ} (hC : HasSum (fun k => ‖A (b k)‖^2) C)
    {n : ℕ} {u : Fin n → F} (hu : Orthonormal ℝ u) :
    (∑ i, ‖A.adjoint (u i)‖^2) ≤ C := by
  classical
  have hs (i : Fin n) : HasSum (fun k => inner ℝ (A (b k)) (u i)^2) (‖A.adjoint (u i)‖^2) := by
    simpa only [ContinuousLinearMap.adjoint_inner_right] using
      basis_hasSum_sq b (A.adjoint (u i))
  have hsum := hasSum_sum (s := Finset.univ) (fun i _ => hs i)
  have hb (k : ι) : (∑ i, inner ℝ (A (b k)) (u i)^2) ≤ ‖A (b k)‖^2 := by
    simpa only [real_inner_comm (A (b k)), Real.norm_eq_abs, sq_abs] using
      hu.sum_inner_products_le (A (b k)) (s := Finset.univ)
  rw [← hsum.tsum_eq, ← hC.tsum_eq]
  exact hsum.summable.tsum_le_tsum hb hC.summable

/-- The finite-frame nuclear bound for `A A*` by its squared Hilbert--Schmidt norm:
`TraceBound (A ∘L A.adjoint) C`.
-/
theorem gram_traceBound {ι : Type*} (b : HilbertBasis ι ℝ E) (A : E →L[ℝ] F)
    {C : ℝ} (hC : HasSum (fun k => ‖A (b k)‖^2) C) : TraceBound (A ∘L A.adjoint) C := by
  have hn : 0 ≤ C := hC.nonneg (fun _ => sq_nonneg _)
  intro n u v hu hv
  have hau := adjoint_frame_bound b A hC hu
  have hav := adjoint_frame_bound b A hC hv
  have hi : (∑ i, inner ℝ (u i) ((A ∘L A.adjoint) (v i))) =
      ∑ i, inner ℝ (A.adjoint (u i)) (A.adjoint (v i)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
  rw [hi]
  have hb : |∑ i, inner ℝ (A.adjoint (u i)) (A.adjoint (v i))| ≤
      ∑ i, ‖A.adjoint (u i)‖ * ‖A.adjoint (v i)‖ := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    exact abs_real_inner_le_norm _ _
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ‖A.adjoint (u i)‖) (fun i => ‖A.adjoint (v i)‖)
  have hp := mul_le_mul hau hav (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hn
  have hn' : 0 ≤ ∑ i, ‖A.adjoint (u i)‖ * ‖A.adjoint (v i)‖ :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact hb.trans ((sq_le_sq₀ hn' hn).mp (hs.trans (by simpa only [← pow_two] using hp)))

/-- Both Gram products have the same trace, in arbitrary Hilbert bases.

The series identity `HasSum (fun j => inner ℝ (c j) ((A ∘L A.adjoint) (c
j))) C`.
-/
theorem gram_hasSum_trace {ι κ : Type*} (b : HilbertBasis ι ℝ E) (c : HilbertBasis κ ℝ F)
    (A : E →L[ℝ] F) {C : ℝ} (hC : HasSum (fun k => ‖A (b k)‖^2) C) :
    HasSum (fun j => inner ℝ (c j) ((A ∘L A.adjoint) (c j))) C := by
  have hs (k : ι) := basis_hasSum_sq c (A (b k))
  have hprod : Summable (fun p : ι × κ => inner ℝ (c p.2) (A (b p.1))^2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    constructor
    · exact fun k => (hs k).summable
    · simpa only [(hs _).tsum_eq] using hC.summable
  have he (j : κ) : inner ℝ (c j) ((A ∘L A.adjoint) (c j)) = ‖A.adjoint (c j)‖^2 := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  have ht (j : κ) : HasSum (fun k => inner ℝ (c j) (A (b k))^2) (‖A.adjoint (c j)‖^2) := by
    have h := basis_hasSum_sq b (A.adjoint (c j))
    have he' (k : ι) : inner ℝ (b k) (A.adjoint (c j)) = inner ℝ (c j) (A (b k)) := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    simpa only [he'] using h
  have hsum : Summable (fun j => inner ℝ (c j) ((A ∘L A.adjoint) (c j))) := by
    have h := hprod.prod_symm.prod
    change Summable (fun j => ∑' k, inner ℝ (c j) (A (b k))^2) at h
    simpa only [(ht _).tsum_eq, he] using h
  apply hsum.hasSum_iff.mpr
  calc
    _ = ∑' j, ∑' k, inner ℝ (c j) (A (b k))^2 :=
      tsum_congr (fun j => (he j).trans (ht j).tsum_eq.symm)
    _ = ∑' k, ∑' j, inner ℝ (c j) (A (b k))^2 := hprod.tsum_comm
    _ = ∑' k, ‖A (b k)‖^2 := tsum_congr (fun k => (hs k).tsum_eq)
    _ = C := hC.tsum_eq

/-- The series identity `HasSum (fun i => ‖evaluationOperator hm hn (b i)‖^2)
(∫ x, m x)`.
-/
theorem evaluationOperator_hasSum_norm {ι : Type*} (b : HilbertBasis ι ℝ FeatureSpace)
    {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) :
    HasSum (fun i => ‖evaluationOperator hm hn (b i)‖^2) (∫ x, m x) := by
  have he (i : ι) : ‖evaluationOperator hm hn (b i)‖^2 =
      inner ℝ (b i) (densityOperator m (b i)) := by
    rw [← evaluationOperator_inner hm hn, real_inner_self_eq_norm_sq]
  simpa only [he] using densityOperator_hasSum_trace b hm

/-- The trace of the kernel operator is bounded by the total mass `∫ m`. -/
theorem kernelOperator_traceBound {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) :
    TraceBound (kernelOperator hm hn) (∫ x, m x) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ FeatureSpace
  exact gram_traceBound b _ (evaluationOperator_hasSum_norm b hm hn)

/-- The trace-class property: `IsTraceClass (kernelOperator hm hn)`. -/
theorem kernelOperator_isTraceClass {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) :
    IsTraceClass (kernelOperator hm hn) := (kernelOperator_traceBound hm hn).isTraceClass

end
end PersymmetricExtremals.Chains.Continuum
