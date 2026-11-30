import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace PersymmetricExtremals.Chains.SineContinuum

open Filter Real
open scoped Topology

noncomputable section

/-- Coefficients tending to zero give uniformly small absolute tails against a nonnegative partition of one. -/
theorem spatialNormal_absolute_tails {α : Type*} (ω : ℕ → ℝ) (a : ℕ → α → ℝ)
    (hω : Tendsto ω atTop (𝓝 0)) (ha : ∀ n s, 0≤a n s)
    (hSum : ∀ s, HasSum (fun n => a n s) 1) :
    (∀ s, Summable (fun n => |ω n*a n s|)) ∧
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ s, (∑' k : ℕ, |ω (k+n)*a (k+n) s|)≤ε := by
  have hEventually (ε : ℝ) (hε : 0<ε) : ∀ᶠ n in atTop, |ω n|≤ε := by
    filter_upwards [Metric.tendsto_nhds.1 hω ε hε] with n hn
    simpa only [Real.dist_eq,sub_zero] using hn.le
  have hAbs (s : α) : Summable (fun n => |ω n*a n s|) := by
    refine (hSum s).summable.of_norm_bounded_eventually_nat ?_
    filter_upwards [hEventually 1 zero_lt_one] with n hn
    rw [Real.norm_of_nonneg (abs_nonneg _),abs_mul,abs_of_nonneg (ha n s)]
    exact mul_le_of_le_one_left (ha n s) hn
  refine ⟨hAbs,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (hEventually ε hε)
  refine ⟨N,?_⟩
  intro n hn s
  have hInjective : Function.Injective (fun k : ℕ => k+n) := fun _ _ he => Nat.add_right_cancel he
  have hx := (hAbs s).comp_injective hInjective
  have hy := (hSum s).summable.comp_injective hInjective
  have ht (k : ℕ) : |ω (k+n)*a (k+n) s| ≤ ε*a (k+n) s := by
    rw [abs_mul,abs_of_nonneg (ha _ _)]
    exact mul_le_mul_of_nonneg_right (hN _ (hn.trans (Nat.le_add_left n k))) (ha _ _)
  have hTail : (∑' k : ℕ, a (k+n) s)≤1 := by
    have h := (hSum s).summable.sum_add_tsum_nat_add n
    rw [(hSum s).tsum_eq] at h
    exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => ha k s)) h.le
  calc
    _ ≤ ∑' k : ℕ, ε*a (k+n) s := hx.tsum_le_tsum ht (hy.mul_left ε)
    _ = ε * ∑' k : ℕ, a (k+n) s := tsum_mul_left
    _ ≤ _ := (mul_le_mul_of_nonneg_left hTail hε.le).trans_eq (mul_one _)

end
end PersymmetricExtremals.Chains.SineContinuum
