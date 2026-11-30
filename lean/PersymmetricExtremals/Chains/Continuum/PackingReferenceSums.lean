import PersymmetricExtremals.Chains.Continuum.ReferenceSpectrum
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

namespace PersymmetricExtremals.Chains.Continuum

open Real
open scoped BigOperators

/-- The harmonic bound on the first `n` positive-indexed reference square roots. -/
theorem packingReferenceSqrt_prefix (n : ℕ) :
    (∑ k ∈ Finset.range n, (1:ℝ)/(2*((k:ℝ)+1)+1)) ≤ log ((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have hn : 0≤(n:ℝ) := Nat.cast_nonneg n
    have h₁ : 0<(n:ℝ)+1 := by positivity
    have h₂ : 0<(n:ℝ)+1+1 := by positivity
    have hlog := log_le_sub_one_of_pos (div_pos h₁ h₂)
    rw [log_div h₁.ne' h₂.ne'] at hlog
    have he : 1/((n:ℝ)+1+1)=1-((n:ℝ)+1)/((n:ℝ)+1+1) := by
      field_simp [h₂.ne']
      ring
    have hl : 1/(2*((n:ℝ)+1)+1)≤1/((n:ℝ)+1+1) :=
      one_div_le_one_div_of_le h₂ (by linarith only [hn])
    linarith only [ih,hlog,he,hl]

/-- A nonpositive weighted tail cannot exceed the discarded reference tail. -/
theorem packingPrefix_from_total {x a : ℕ → ℝ} (hx : Summable x) (ha : Summable a)
    (hnx : ∀ i, 0≤x i) (n : ℕ) :
    (∑ i ∈ Finset.range n, (x i-a i)) = (∑' i, (x i-a i))-
      (∑' i, (x (i+n)-a (i+n))) ∧
    (∑ i ∈ Finset.range n, (x i-a i)) ≤ (∑' i, (x i-a i))+(∑' i, a (i+n)) := by
  have he := (hx.sub ha).sum_add_tsum_nat_add n
  have hs : (∑ i ∈ Finset.range n, (x i-a i)) = (∑' i, (x i-a i))-
      (∑' i, (x (i+n)-a (i+n))) := eq_sub_of_add_eq he
  refine ⟨hs,?_⟩
  have hxt := (summable_nat_add_iff n).2 hx
  have hat := (summable_nat_add_iff n).2 ha
  rw [hs,hxt.tsum_sub hat]
  have hpos : 0≤∑' i, x (i+n) := tsum_nonneg fun _ => hnx _
  linarith only [hpos]

end PersymmetricExtremals.Chains.Continuum
