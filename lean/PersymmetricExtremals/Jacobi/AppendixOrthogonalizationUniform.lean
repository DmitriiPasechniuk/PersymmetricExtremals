import PersymmetricExtremals.Jacobi.AppendixSampling
import PersymmetricExtremals.Jacobi.AppendixOrthogonalizationUniformPolynomials

namespace PersymmetricExtremals

open Polynomial Matrix Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The common witness for all the quantitative conclusions of A.12. -/
theorem appendix_orthogonalization_uniform {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ,
      let N := (n:ℝ)+1
      let m := (n+1)/2+1
      ((∀ i j : Fin (n+1), i.val≤m → j.val≤m → |appendixGramError hβ i j|≤C/N) ∧
        |(appendixRawMass hβ n)⁻¹-1|≤C/N) ∧
      ∀ i : Fin (n+1), i.val≤m →
        let p₀ := shiftedModelPolynomial hβ n i
        let p := (appendixTargetMeasure hβ n).orthogonalPolynomial i
        let z₀ := (shiftedNodes hβ n).value
        let z := (articleNodes β hβ (n+1)).value
        ((∀ x : Fin i.val → ℝ, C⁻¹*(∑ j, (x j)^2)≤x ⬝ᵥ (appendixGramBlock hβ i *ᵥ x)) ∧
          (∑ j : Fin i.val, |appendixProjectionRow hβ i j|)≤C ∧
          |appendixGramSigma hβ i-1|≤C/N) ∧
        (p=(sqrt ((appendixRawMass hβ n)⁻¹))⁻¹ • appendixRawOrthonormalPolynomial hβ i ∧
          ∀ k : Fin (n+1), ∀ x∈uIcc (z₀ k) (z k),
            let κ := (appendixPairEdgeIndex k:ℝ)
            let r := sqrt (N*appendixPolynomialWeight hβ k)
            r*(|p₀.eval x|+|p.eval x|)≤C ∧
              r*(|p₀.derivative.eval x|+|p.derivative.eval x|)≤C*N^2/κ) ∧
        C⁻¹*((i.val:ℝ)+1)≤(p₀.eval (z₀ 0))^2 ∧
        (p₀.eval (z₀ 0))^2≤C*((i.val:ℝ)+1) ∧
        |p.eval (z 0)|≤C*sqrt ((i.val:ℝ)+1) := by
  obtain ⟨A,hA,hSample⟩ := appendix_sampling_uniform hβ
  obtain ⟨d,B,hd,hB,hGram⟩ := appendix_uniform_gram_from_sampling hβ hA hSample
  obtain ⟨c,G,hc,hG,hPoly⟩ := appendix_uniform_polynomials_from_sampling hβ hA hSample
  obtain ⟨E,hE,hEntry⟩ := appendix_gram_entry_bound hβ
  obtain ⟨M,hM,hMass⟩ := appendix_weight_normalization_rate hβ
  let C := max (max d⁻¹ c⁻¹) (max (max B G) (max E M))
  have hB' : B≤C := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hG' : G≤C := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hE' : E≤C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM' : M≤C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hD' : d⁻¹≤C := (le_max_left _ _).trans (le_max_left _ _)
  have hC' : c⁻¹≤C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 0<C := hB.trans_le hB'
  have hLower : C⁻¹≤d := inv_le_of_inv_le₀ hd hD'
  have hLower' : C⁻¹≤c := inv_le_of_inv_le₀ hc hC'
  refine ⟨C,hC,?_⟩
  intro n
  let N := (n:ℝ)+1
  let m := (n+1)/2+1
  have hN : 0<N := by dsimp only [N]; positivity
  have hIndex (i : Fin (n+1)) (hi : i.val≤m) : (i.val:ℝ)≤N/2+1 := by
    have H : 2*i.val≤n+1+2 := by dsimp only [m] at hi; omega
    have H' : (2:ℝ)*(i.val:ℝ)≤((n:ℝ)+1)+2 := by exact_mod_cast H
    dsimp only [N]
    linarith only [H']
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j hi hj
    exact (hEntry n i j (hIndex i hi) (hIndex j hj)).trans
      (div_le_div_of_nonneg_right hE' hN.le)
  · exact (hMass n).trans (div_le_div_of_nonneg_right hM' hN.le)
  · intro i hi
    obtain ⟨hQ,_,hRow,hSig⟩ := hGram n i hi
    obtain ⟨hSeg,hLo,hUp,hTarget⟩ := hPoly n i hi
    refine ⟨⟨?_,hRow.trans hB',hSig.trans (div_le_div_of_nonneg_right hB' hN.le)⟩,
      ⟨appendix_canonical_orthonormal_polynomial hβ i,?_⟩,?_,?_,?_⟩
    · intro x
      exact (mul_le_mul_of_nonneg_right hLower (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans (hQ x)
    · intro k x hx
      obtain ⟨hV,hD⟩ := hSeg k x hx
      exact ⟨hV.trans hG',hD.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hG' (sq_nonneg _)) (Nat.cast_nonneg _))⟩
    · exact (mul_le_mul_of_nonneg_right hLower' (by positivity)).trans hLo
    · exact hUp.trans (mul_le_mul_of_nonneg_right hG' (by positivity))
    · exact hTarget.trans (mul_le_mul_of_nonneg_right hG' (sqrt_nonneg _))

end
end PersymmetricExtremals
