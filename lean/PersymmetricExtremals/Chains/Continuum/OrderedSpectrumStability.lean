import PersymmetricExtremals.Chains.Continuum.OrderedSpectrum

namespace PersymmetricExtremals.Chains.Continuum

open Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem orderedSpectrum_quadratic_perturbation (A B : E →L[ℝ] E) (x : E) :
    inner ℝ x (A x) ≤ inner ℝ x (B x)+‖A-B‖*‖x‖^2 := by
  have h : inner ℝ x ((A-B) x)≤‖A-B‖*‖x‖^2 := by
    calc
      _ ≤ ‖x‖*‖(A-B) x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖*(‖A-B‖*‖x‖) := mul_le_mul_of_nonneg_left ((A-B).le_opNorm x) (norm_nonneg _)
      _ = _ := by ring
  rw [sub_apply,inner_sub_right] at h
  linarith only [h]

/-- Ordered positive eigenvalues, including the padded zeros, vary by at
most the operator norm of a symmetric compact perturbation. -/
theorem orderedSpectrum_le_add_norm (A B : E →L[ℝ] E) (hc : IsCompactOperator B)
    (hs : B.IsSymmetric) (k : ℕ) :
    orderedSpectrum A k≤orderedSpectrum B k+‖A-B‖ := by
  obtain ⟨v,hv⟩ := orderedSpectrum_constraints B hc hs k
  refine orderedSpectrum_le_of_constraints (fun i => innerSL ℝ (v i)) (by simp)
    (add_nonneg (orderedSpectrum_nonneg B k) (norm_nonneg _)) ?_
  intro x hx
  have hB := hv x hx
  calc
    _ ≤ inner ℝ x (B x)+‖A-B‖*‖x‖^2 := orderedSpectrum_quadratic_perturbation A B x
    _ ≤ orderedSpectrum B k*‖x‖^2+‖A-B‖*‖x‖^2 := add_le_add hB le_rfl
    _ = _ := by ring

theorem orderedSpectrum_abs_sub_le (A B : E →L[ℝ] E)
    (hcA : IsCompactOperator A) (hA : A.IsSymmetric)
    (hcB : IsCompactOperator B) (hB : B.IsSymmetric) (k : ℕ) :
    |orderedSpectrum A k-orderedSpectrum B k|≤‖A-B‖ := by
  have h₁ := orderedSpectrum_le_add_norm A B hcB hB k
  have h₂ := orderedSpectrum_le_add_norm B A hcA hA k
  rw [norm_sub_rev] at h₂
  exact abs_le.2 ⟨by linarith only [h₂],by linarith only [h₁]⟩

theorem tendsto_orderedSpectrum {ι : Type*} {l : Filter ι} {A : ι → E →L[ℝ] E} {B : E →L[ℝ] E}
    (h : Tendsto A l (𝓝 B)) (hc : ∀ᶠ i in l, IsCompactOperator (A i))
    (hs : ∀ᶠ i in l, (A i).IsSymmetric) (hcB : IsCompactOperator B) (hsB : B.IsSymmetric) (k : ℕ) :
    Tendsto (fun i => orderedSpectrum (A i) k) l (𝓝 (orderedSpectrum B k)) := by
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  filter_upwards [hc,hs,Metric.tendsto_nhds.1 h ε hε] with i hci hsi hi
  rw [Real.dist_eq]
  exact (orderedSpectrum_abs_sub_le (A i) B hci hsi hcB hsB k).trans_lt (by simpa only [dist_eq_norm] using hi)

end PersymmetricExtremals.Chains.Continuum
