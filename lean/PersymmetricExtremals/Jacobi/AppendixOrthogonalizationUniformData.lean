import PersymmetricExtremals.Jacobi.AppendixGramLowerFromSampling
import PersymmetricExtremals.Jacobi.AppendixGramSchurBounds
import PersymmetricExtremals.Jacobi.AppendixSamplingFiniteSizes

namespace PersymmetricExtremals

open Polynomial Matrix Real PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The uniform sampling inequality at the two concrete sets of nodes. -/
def appendixSamplingBound {β : ℝ} (hβ : -1<β) (A : ℝ) : Prop :=
  ∀ n : ℕ, 4≤n+1 → ∀ p : ℝ[X], p.natDegree≤(n+1)/2+1 →
    (∑ k : Fin (n+1), appendixPolynomialWeight hβ k*|p.eval ((shiftedNodes hβ n).value k)|^2)≤
      A*(∑ k : Fin (n+1), appendixRawWeight hβ k*|p.eval ((articleNodes β hβ (n+1)).value k)|^2)

/-- All quantitative Gram consequences for the orthogonalization data once
the concrete uniform sampling estimate is established. -/
theorem appendix_uniform_gram_from_sampling {β : ℝ} (hβ : -1<β) {A : ℝ} (hA : 0<A)
    (hSample : appendixSamplingBound hβ A) :
    ∃ d B : ℝ, 0<d ∧ 0<B ∧ ∀ n : ℕ, ∀ i : Fin (n+1), i.val≤(n+1)/2+1 →
      (∀ x : Fin i.val → ℝ, d*(∑ j, (x j)^2)≤x ⬝ᵥ (appendixGramBlock hβ i *ᵥ x)) ∧
      d≤appendixGramSigma hβ i ∧
      (∑ j : Fin i.val, |appendixProjectionRow hβ i j|)≤B ∧
      |appendixGramSigma hβ i-1|≤B/((n:ℝ)+1) := by
  choose a ha hFixed using appendix_sampling_fixed_size hβ
  obtain ⟨C,hC,hEntry⟩ := appendix_gram_entry_bound hβ
  let A' := A+∑ n ∈ Finset.range 3, a n
  have hA' : 0<A' := add_pos_of_pos_of_nonneg hA (Finset.sum_nonneg fun n _ => (ha n).le)
  let d := A'⁻¹
  let B := max (C/d) (C*(1+C/d))
  have hd : 0<d := inv_pos_of_pos hA'
  have hB : 0<B := (div_pos hC hd).trans_le (le_max_left _ _)
  refine ⟨d,B,hd,hB,?_⟩
  intro n i hi
  have hSampling (p : ℝ[X]) (hp : p.natDegree ≤ i.val) :
      (∑ k : Fin (n+1), appendixPolynomialWeight hβ k*|p.eval ((shiftedNodes hβ n).value k)|^2)≤
        A'*(∑ k : Fin (n+1), appendixRawWeight hβ k*|p.eval ((articleNodes β hβ (n+1)).value k)|^2) := by
    let R := ∑ k : Fin (n+1), appendixRawWeight hβ k*|p.eval ((articleNodes β hβ (n+1)).value k)|^2
    have hR : 0≤R := Finset.sum_nonneg fun k _ => mul_nonneg (appendix_raw_weight_pos hβ k).le (sq_nonneg _)
    by_cases hn : 4≤n+1
    · exact (hSample n hn p (hp.trans hi)).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => (ha k).le)) hR)
    · have hAN : a n≤A' := (Finset.single_le_sum (fun k _ => (ha k).le)
        (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left hA.le)
      exact (hFixed n p (hp.trans_lt i.isLt)).trans (mul_le_mul_of_nonneg_right hAN hR)
  have hiR : (i.val:ℝ)≤((n:ℝ)+1)/2+1 := by
    have H : 2*i.val≤(n+1)+2 := by omega
    have H' : (2:ℝ)*(i.val:ℝ)≤((n:ℝ)+1)+2 := by exact_mod_cast H
    linarith only [H']
  have hDiag : |appendixGramError hβ i i|≤C/((n:ℝ)+1) := hEntry n i i hiR hiR
  have hRow (j : Fin i.val) : |appendixGramRow hβ i j|≤C/((n:ℝ)+1) := by
    have H : ((appendixEarlierDegree i j).val:ℝ)≤(i.val:ℝ) := by exact_mod_cast j.isLt.le
    exact hEntry n i (appendixEarlierDegree i j) hiR (H.trans hiR)
  obtain ⟨hG,hSigma⟩ := appendix_gram_lower_from_sampling hβ i hA' hSampling
  obtain ⟨hL,hD⟩ := appendix_gram_schur_bounds hβ i hC hd hDiag hRow hG
  exact ⟨hG,hSigma,hL.trans (le_max_left _ _),
    hD.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end
end PersymmetricExtremals
