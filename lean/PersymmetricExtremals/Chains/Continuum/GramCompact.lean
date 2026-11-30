import PersymmetricExtremals.Chains.Continuum.GramSpectrum

/-! Compactness of A* A implies compactness of A.
Source: Riesz and Sz.-Nagy, Functional Analysis — nonzero spectra of Gram operators. The needed form
is proved here.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open Set Metric
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

/-- The bound `‖A x - A y‖^2 ≤ ‖x-y‖ * ‖(A.adjoint ∘L A) x - (A.adjoint ∘L A)
y‖`.

Source: Riesz and Sz.-Nagy, Functional Analysis — nonzero spectra of Gram operators.
-/
theorem gram_distance_sq (A : E →L[ℝ] F) (x y : E) :
    ‖A x - A y‖^2 ≤ ‖x-y‖ * ‖(A.adjoint ∘L A) x - (A.adjoint ∘L A) y‖ := by
  rw [← map_sub, ← map_sub]
  have he : ‖A (x-y)‖^2 = inner ℝ (x-y) ((A.adjoint ∘L A) (x-y)) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  rw [he]
  exact real_inner_le_norm _ _

/-- Compactness of A* A implies compactness of A. The proof transfers finite covers of the Gram
image using its quadratic distance estimate.

Compactness: `IsCompactOperator A`.

Source: Riesz and Sz.-Nagy, Functional Analysis — nonzero spectra of Gram operators.
-/
theorem isCompact_of_adjoint_comp (A : E →L[ℝ] F)
    (hA : IsCompactOperator (A.adjoint ∘L A)) : IsCompactOperator A := by
  classical
  have ht := (hA.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  have hb : TotallyBounded (A '' closedBall 0 1) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨t, hts, htf, hcover⟩ := Metric.finite_approx_of_totallyBounded ht
      (ε^2/2) (by positivity)
    have hr (y : t) : ∃ x ∈ closedBall (0 : E) 1, (A.adjoint ∘L A) x = (y : E) := hts y.property
    choose r hrb hre using hr
    let : Fintype t := htf.fintype
    refine ⟨range (fun y : t => A (r y)), finite_range _, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hc := hcover (mem_image_of_mem (A.adjoint ∘L A) hx)
    simp only [mem_iUnion] at hc ⊢
    obtain ⟨y, hy, hxy⟩ := hc
    refine ⟨A (r ⟨y, hy⟩), ⟨⟨y, hy⟩, rfl⟩, ?_⟩
    have hdist : ‖(A.adjoint ∘L A) x - (A.adjoint ∘L A) (r ⟨y,hy⟩)‖ < ε^2/2 := by
      rw [hre]
      simpa only [dist_eq_norm] using mem_ball.mp hxy
    have hx' : ‖x‖ ≤ 1 := by simpa using mem_closedBall.mp hx
    have hr' : ‖r ⟨y,hy⟩‖ ≤ 1 := by simpa using mem_closedBall.mp (hrb ⟨y,hy⟩)
    have hd : ‖x-r ⟨y,hy⟩‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    have he := (gram_distance_sq A x (r ⟨y,hy⟩)).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    rw [mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (A x - A (r ⟨y,hy⟩))]
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall
    A.toLinearMap zero_lt_one).mpr (hb.closure.isCompact_of_isClosed isClosed_closure)

/-- Compactness: `IsCompactOperator (evaluationOperator hm hn)`.

Source: Riesz and Sz.-Nagy, Functional Analysis — nonzero spectra of Gram operators.
-/
theorem evaluationOperator_isCompact {m : ℝ → ℝ} (hm : MeasureTheory.Integrable m)
    (hn : ∀ x, 0 ≤ m x) : IsCompactOperator (evaluationOperator hm hn) := by
  apply isCompact_of_adjoint_comp
  rw [evaluationOperator_adjoint_comp]
  exact densityOperator_isCompact hm

/-- Compactness: `IsCompactOperator (kernelOperator hm hn)`.

Source: Riesz and Sz.-Nagy, Functional Analysis — nonzero spectra of Gram operators.
-/
theorem kernelOperator_isCompact {m : ℝ → ℝ} (hm : MeasureTheory.Integrable m)
    (hn : ∀ x, 0 ≤ m x) : IsCompactOperator (kernelOperator hm hn) :=
  (evaluationOperator_isCompact hm hn).comp_clm _

end
end PersymmetricExtremals.Chains.Continuum
