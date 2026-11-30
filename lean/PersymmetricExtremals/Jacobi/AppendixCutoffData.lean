import PersymmetricExtremals.Jacobi.AppendixNodeError
import PersymmetricExtremals.Finite.NodeWeightRatios
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.NumberTheory.Harmonic.Bounds

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite.CosineModel
open scoped ContDiff
noncomputable section

/-- The node displacement used in Appendix A.6. -/
def appendixNodeDisplacement {β : ℝ} (hβ : -1<β) {n : ℕ} (i : Fin (n+1)) : ℝ :=
  (articleNodes β hβ (n+1)).value i-(shiftedNodes hβ n).value i

/-- Nodes above the printed comparison threshold. -/
def appendixComparisonSubset {β : ℝ} (hβ : -1<β) (n : ℕ) (u : ℝ) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => u≤(shiftedNodes hβ n).value i

/-- The complement of (A_{1/4}) used in the cutoff product. -/
def appendixCutoffOuter {β : ℝ} (hβ : -1<β) (n : ℕ) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => (shiftedNodes hβ n).value i<1/4

theorem appendix_mem_cutoff_outer {β : ℝ} (hβ : -1<β) {n : ℕ} {i : Fin (n+1)} :
    i∈appendixCutoffOuter hβ n ↔ (shiftedNodes hβ n).value i<1/4 := by
  simp only [appendixCutoffOuter,Finset.mem_filter,Finset.mem_univ,true_and]

theorem appendix_cutoff_outer_eq_compl {β : ℝ} (hβ : -1<β) (n : ℕ) :
    appendixCutoffOuter hβ n=(appendixComparisonSubset hβ n (1/4))ᶜ := by
  ext i
  simp only [appendix_mem_cutoff_outer,appendixComparisonSubset,Finset.mem_compl,
    Finset.mem_filter,Finset.mem_univ,true_and,not_le]

def appendixCutoffProduct {β : ℝ} (hβ : -1<β) (n : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ appendixCutoffOuter hβ n,
    (x-(shiftedNodes hβ n).value i)/(x-(articleNodes β hβ (n+1)).value i)

/-- A specific smooth cutoff satisfying the printed support and plateau conditions. -/
def appendixCutoffFunction (x : ℝ) : ℝ := Real.smoothTransition (8*x-3)

theorem appendix_cutoff_contDiff : ContDiff ℝ ∞ appendixCutoffFunction := by
  exact Real.smoothTransition.contDiff.comp (by
    exact (contDiff_const.mul contDiff_id).sub contDiff_const)

theorem appendix_cutoff_bounds (x : ℝ) :
    0≤appendixCutoffFunction x ∧ appendixCutoffFunction x≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem appendix_cutoff_eq_zero {x : ℝ} (hx : x≤3/8) : appendixCutoffFunction x=0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [hx])

theorem appendix_cutoff_eq_one {x : ℝ} (hx : 1/2≤x) : appendixCutoffFunction x=1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hx])

def appendixSmoothedCutoffProduct {β : ℝ} (hβ : -1<β) (n : ℕ) (x : ℝ) : ℝ :=
  1+appendixCutoffFunction x*(appendixCutoffProduct hβ n x-1)

def appendixCutoffWeightFactor {β : ℝ} (hβ : -1<β) {n : ℕ} (i : Fin (n+1)) : ℝ :=
  (shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i/
    appendixSmoothedCutoffProduct hβ n ((shiftedNodes hβ n).value i)

/-- Both kinds of nodes in the outer product have the printed separation, for large size. -/
theorem appendix_cutoff_outer_separation {β : ℝ} (hβ : -1<β) :
    ∃ n₀ : ℕ, ∀ n≥n₀, ∀ i∈appendixCutoffOuter hβ n, ∀ x : ℝ, 3/8≤x →
      (1/8:ℝ)≤x-(shiftedNodes hβ n).value i ∧
      (1/10:ℝ)≤x-(articleNodes β hβ (n+1)).value i := by
  obtain ⟨C,hC,hD⟩ := appendix_node_error hβ
  let m := ⌈40*C⌉₊
  refine ⟨m,?_⟩
  intro n hn i hi x hx
  let N := (n:ℝ)+1
  let F := (appendixFarIndex i:ℝ)
  let z := (articleNodes β hβ (n+1)).value i
  let z₀ := (shiftedNodes hβ n).value i
  have hN : 0<N := by dsimp only [N]; positivity
  have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hF : 1≤F := by dsimp only [F]; exact_mod_cast Nat.succ_le_of_lt (appendixFarIndex_pos i)
  have hQ : 40*C≤(n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hQ' : 40*C≤N^2 := by
    have H := mul_le_mul_of_nonneg_right hN₁ hN.le
    dsimp only [N] at H ⊢
    nlinarith only [hQ,H]
  have hErr : |z-z₀|≤1/40 := by
    have H : N^2*|z-z₀|≤C := (hD n i).trans (div_le_self hC.le hF)
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<40)).mpr
    by_contra! h
    have H₁ := mul_lt_mul_of_pos_left h hC
    have H₂ := mul_le_mul_of_nonneg_right hQ' (abs_nonneg (z-z₀))
    nlinarith only [H,H₁,H₂]
  have hModel : z₀<1/4 := (appendix_mem_cutoff_outer hβ).mp hi
  exact ⟨by linarith only [hModel,hx],by linarith only [hModel,hx,(abs_le.mp hErr).2]⟩

end
end PersymmetricExtremals
