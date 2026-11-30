import PersymmetricExtremals.Jacobi.AppendixCutoffLogBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace PersymmetricExtremals

open Real Set Filter PersymmetricExtremals.Finite.CosineModel
open scoped ContDiff Topology
noncomputable section

/-- The product, its exponential form, and the first two derivatives on the separated domain. -/
theorem appendix_cutoff_product_derivatives {β : ℝ} (hβ : -1<β) (n : ℕ) (x : ℝ)
    (hSep : ∀ i∈appendixCutoffOuter hβ n, (1/8:ℝ)≤x-(shiftedNodes hβ n).value i ∧
      (1/10:ℝ)≤x-(articleNodes β hβ (n+1)).value i) :
    let P := appendixCutoffProduct hβ n
    let F (y : ℝ) := log (P y)
    let G := appendixSmoothedCutoffProduct hβ n
    let η := appendixCutoffFunction
    P x=exp (F x) ∧ deriv P x=P x*deriv F x ∧
      deriv (deriv P) x=P x*(deriv F x^2+deriv (deriv F) x) ∧
      deriv G x=deriv η x*(P x-1)+η x*deriv P x ∧
      deriv (deriv G) x=deriv (deriv η) x*(P x-1)+2*deriv η x*deriv P x+
        η x*deriv (deriv P) x := by
  let P := appendixCutoffProduct hβ n
  let F (y : ℝ) := log (P y)
  let G := appendixSmoothedCutoffProduct hβ n
  let η := appendixCutoffFunction
  let J := appendixCutoffOuter hβ n
  let z₀ (i : Fin (n+1)) := (shiftedNodes hβ n).value i
  let z₁ (i : Fin (n+1)) := (articleNodes β hβ (n+1)).value i
  let U := Ioi (x-1/20)
  have hx : x∈U := sub_lt_self _ (by norm_num : (0:ℝ)<1/20)
  have hD (y : ℝ) (hy : y∈U) (i : Fin (n+1)) (hi : i∈J) : z₀ i<y ∧ z₁ i<y := by
    change x-1/20<y at hy
    obtain ⟨h₀,h₁⟩ := hSep i hi
    exact ⟨by dsimp only [z₀]; linarith only [h₀,hy],by dsimp only [z₁]; linarith only [h₁,hy]⟩
  have hPos (y : ℝ) (hy : y∈U) : 0<P y := by
    change 0<∏ i ∈ J, (y-z₀ i)/(y-z₁ i)
    exact Finset.prod_pos fun i hi => div_pos (sub_pos.mpr (hD y hy i hi).1) (sub_pos.mpr (hD y hy i hi).2)
  have hCD (y : ℝ) (hy : y∈U) : ContDiffAt ℝ 2 P y := by
    change ContDiffAt ℝ 2 (fun t : ℝ => ∏ i ∈ J, (t-z₀ i)/(t-z₁ i)) y
    apply contDiffAt_prod
    intro i hi
    have h₀ : ContDiffAt ℝ 2 (fun t : ℝ => t-z₀ i) y := by fun_prop
    have h₁ : ContDiffAt ℝ 2 (fun t : ℝ => t-z₁ i) y := by fun_prop
    exact h₀.div h₁ (sub_pos.mpr (hD y hy i hi).2).ne'
  have hFCD (y : ℝ) (hy : y∈U) : ContDiffAt ℝ 2 F y := (hCD y hy).log (hPos y hy).ne'
  have hPExp (y : ℝ) (hy : y∈U) : P y=exp (F y) := (exp_log (hPos y hy)).symm
  have hP₁ (y : ℝ) (hy : y∈U) : HasDerivAt P (P y*deriv F y) y := by
    have h := ((hFCD y hy).differentiableAt (by norm_num)).hasDerivAt.exp
    rw [← hPExp y hy] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact hPExp t ht
  have hFD : HasDerivAt (deriv F) (deriv (deriv F) x) x := by
    have h : ContDiffAt ℝ 1 (deriv F) x := (hFCD x hx).derivWithin (by norm_num)
    exact (h.differentiableAt (by norm_num)).hasDerivAt
  have hP₂ : HasDerivAt (deriv P) (P x*(deriv F x^2+deriv (deriv F) x)) x := by
    have h := (hP₁ x hx).mul hFD
    have he : P x*deriv F x*deriv F x+P x*deriv (deriv F) x=
        P x*(deriv F x^2+deriv (deriv F) x) := by ring
    rw [he] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact (hP₁ t ht).deriv
  have hη (t : ℝ) : HasDerivAt η (deriv η t) t :=
    ((appendix_cutoff_contDiff.differentiable (by simp)) t).hasDerivAt
  have hηCD : ContDiff ℝ 2 η := appendix_cutoff_contDiff.of_le (by simp)
  have hη' : HasDerivAt (deriv η) (deriv (deriv η) x) x :=
    (hηCD.differentiable_deriv_two x).hasDerivAt
  have hG₁ (t : ℝ) (ht : t∈U) :
      HasDerivAt G (deriv η t*(P t-1)+η t*deriv P t) t := by
    have hP : HasDerivAt P (deriv P t) t := ((hCD t ht).differentiableAt (by norm_num)).hasDerivAt
    exact ((hη t).mul (hP.sub_const 1)).const_add 1
  have hG₂ : HasDerivAt (deriv G)
      (deriv (deriv η) x*(P x-1)+2*deriv η x*deriv P x+η x*deriv (deriv P) x) x := by
    have hP : HasDerivAt P (deriv P x) x := ((hCD x hx).differentiableAt (by norm_num)).hasDerivAt
    have hP' : HasDerivAt (deriv P) (deriv (deriv P) x) x := by
      have h : ContDiffAt ℝ 1 (deriv P) x := (hCD x hx).derivWithin (by norm_num)
      exact (h.differentiableAt (by norm_num)).hasDerivAt
    have H := (hη'.mul (hP.sub_const 1)).add ((hη x).mul hP')
    have hEq : (deriv (deriv η) x*(P x-1)+deriv η x*deriv P x)+
        (deriv η x*deriv P x+η x*deriv (deriv P) x)=
        deriv (deriv η) x*(P x-1)+2*deriv η x*deriv P x+η x*deriv (deriv P) x := by ring
    rw [hEq] at H
    apply H.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact (hG₁ t ht).deriv
  exact ⟨hPExp x hx,(hP₁ x hx).deriv,hP₂.deriv,(hG₁ x hx).deriv,hG₂.deriv⟩

end
end PersymmetricExtremals
