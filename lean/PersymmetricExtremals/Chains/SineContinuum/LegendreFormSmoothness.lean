import PersymmetricExtremals.Chains.SineContinuum.LegendreFormWeightJets
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace PersymmetricExtremals.Chains.SineContinuum.LegendreForm

open Real Set
open scoped ContDiff
noncomputable section

private theorem contDiffOn_three_of_derivatives {f : ℝ → ℝ}
    (hD : ∀ s ∈ Ioo (0:ℝ) π, ∀ k ≤ (2:ℕ),
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f s) s)
    (h₃ : ContinuousOn (iteratedDeriv 3 f) (Ioo (0:ℝ) π)) :
    ContDiffOn ℝ 3 f (Ioo (0:ℝ) π) := by
  have hd (k : ℕ) (hk : k ≤ 2) : DifferentiableOn ℝ (iteratedDeriv k f) (Ioo (0:ℝ) π) :=
    fun s hs => (hD s hs k hk).differentiableAt.differentiableWithinAt
  have hc₃ : ContDiffOn ℝ 0 (iteratedDeriv 3 f) (Ioo (0:ℝ) π) :=
    contDiffOn_zero.mpr h₃
  have hc₂ : ContDiffOn ℝ 1 (iteratedDeriv 2 f) (Ioo (0:ℝ) π) := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mpr
    refine ⟨hd 2 (by norm_num),by simp,?_⟩
    rw [← iteratedDeriv_succ]
    exact hc₃
  have hc₁ : ContDiffOn ℝ 2 (iteratedDeriv 1 f) (Ioo (0:ℝ) π) := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).mpr
    refine ⟨hd 1 (by norm_num),by simp,?_⟩
    rw [← iteratedDeriv_succ]
    exact hc₂
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 2) isOpen_Ioo).mpr
  have h0 := hd 0 (by norm_num)
  rw [iteratedDeriv_zero] at h0
  refine ⟨h0,by simp,?_⟩
  simpa only [iteratedDeriv_one] using hc₁

theorem leftKernelBranch_contDiffOn_three (t : ℝ) :
    ContDiffOn ℝ 3 (leftKernelBranch t) (Ioo (0:ℝ) π) := by
  apply contDiffOn_three_of_derivatives (fun _ hx => leftKernelBranch_iterated_hasDerivAt t hx)
  have hc := ((continuousOn_const (c := (π/2)*rightMode t)).mul
    (leftIterated_continuousOn (j := 3) (by norm_num) (by norm_num)))
  refine (hc.mono Ioo_subset_Ico_self).congr ?_
  exact fun x _ => iteratedDeriv_leftKernelBranch 3 x t

theorem rightKernelBranch_contDiffOn_three (t : ℝ) :
    ContDiffOn ℝ 3 (rightKernelBranch t) (Ioo (0:ℝ) π) := by
  apply contDiffOn_three_of_derivatives (fun _ hx => rightKernelBranch_iterated_hasDerivAt t hx)
  have hc := ((continuousOn_const (c := (π/2)*leftMode t)).mul
    (rightIterated_continuousOn (j := 3) (by norm_num) (by norm_num)))
  refine (hc.mono Ioo_subset_Ioc_self).congr ?_
  exact fun x _ => iteratedDeriv_rightKernelBranch 3 x t

theorem kernel_continuousOn_closed {t : ℝ} (ht : t ∈ Ioo (0:ℝ) π) :
    ContinuousOn (fun s => kernel s t) (Icc (0:ℝ) π) := by
  have hL : ContinuousOn (fun s => kernel s t) (Icc (0:ℝ) t) := by
    have hc : ContinuousOn (leftKernelBranch t) (Icc (0:ℝ) t) :=
      (continuousOn_const (c := (π/2)*rightMode t)).mul
        (HasDerivAt.continuousOn fun _ hx => leftMode_hasDerivAt ⟨hx.1,hx.2.trans_lt ht.2⟩)
    exact hc.congr fun _ hx => kernel_left hx.2
  have hR : ContinuousOn (fun s => kernel s t) (Icc t π) := by
    have hc : ContinuousOn (rightKernelBranch t) (Icc t π) :=
      (continuousOn_const (c := (π/2)*leftMode t)).mul
        (HasDerivAt.continuousOn fun _ hx => rightMode_hasDerivAt ⟨ht.1.trans_le hx.1,hx.2⟩)
    exact hc.congr fun _ hx => kernel_right hx.1
  refine (hL.union_of_isClosed hR isClosed_Icc isClosed_Icc).mono ?_
  intro s hs
  rcases le_total s t with h | h
  · exact Or.inl ⟨hs.1,h⟩
  · exact Or.inr ⟨h,hs.2⟩

end
end PersymmetricExtremals.Chains.SineContinuum.LegendreForm
