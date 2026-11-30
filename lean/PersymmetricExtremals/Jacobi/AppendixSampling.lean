import PersymmetricExtremals.Jacobi.AppendixSamplingCosineSide
import PersymmetricExtremals.Jacobi.AppendixSamplingJacobiSide
import PersymmetricExtremals.Jacobi.AppendixSamplingFiniteSizes

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- Uniform squared polynomial sampling for the affine cosine and Jacobi measures. -/
theorem appendix_sampling_uniform {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 4≤n+1 → ∀ f : ℝ[X], f.natDegree≤(n+1)/2+1 →
      (∑ k : Fin (n+1), appendixPolynomialWeight hβ k*|f.eval ((shiftedNodes hβ n).value k)|^2)≤
        C*(∑ k : Fin (n+1), appendixRawWeight hβ k*|f.eval ((articleNodes β hβ (n+1)).value k)|^2) := by
  obtain ⟨B,A,hB,hA,n₀,hCos⟩ := appendix_sampling_cosine_side hβ
  obtain ⟨n₁,c,C,hc,hC,hGauss⟩ := appendix_sampling_jacobi_side hβ
  let D := A^3*(C/c)
  have hD : 0<D := by dsimp only [D]; positivity
  apply appendix_sampling_absorb_finite hβ D hD (max n₀ n₁)
  intro n hn f hf
  have hn₀ : n₀≤n := (le_max_left _ _).trans hn
  have hn₁ : n₁≤n+1 := (le_max_right _ _).trans (hn.trans (Nat.le_succ _))
  let m := (n+1)/2+1
  let α := π-B/(m:ℝ)
  let Y := appendixAngularWeight 1 (β+3/2)
  let T (t : ℝ) := f.eval ((1-epsilon β n)*cos t+epsilon β n)
  let I := appendixSamplingClippedNorm β (n+1) f
  let R := ∑ k : Fin (n+1), appendixRawWeight hβ k*|f.eval ((articleNodes β hβ (n+1)).value k)|^2
  obtain ⟨_,_,_,hC'⟩ := hCos n hn₀
  obtain ⟨hMZ,hRemez,hClip⟩ := hC' f hf
  obtain ⟨Q,_,hWeights,hEst⟩ := hGauss n hn₁
  obtain ⟨_,hIntegral,hQuad⟩ := hEst f hf
  have hP : c*I≤C*R := by
    refine (hIntegral.trans_eq hQuad).trans ?_
    dsimp only [R]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have H := (hWeights i).2.2.2.2.2.2.2
    have H' := mul_le_mul_of_nonneg_right H (sq_nonneg |f.eval ((articleNodes β hβ (n+1)).value i)|)
    exact (H'.trans_eq (by ring)).trans_eq' (by ring)
  have hI : I≤(C/c)*R := by
    refine ((le_div_iff₀ hc).mpr ((mul_comm I c).le.trans hP)).trans_eq ?_
    ring
  have hClip' : (∫ t in (-α)..α, |T t|^2*Y t)≤A*I := by
    simpa only [I,appendixSamplingClippedNorm,α,m,T,Y,Nat.cast_succ] using hClip
  calc
    _ ≤ A*(∫ t in (-π)..π, |T t|^2*Y t) := hMZ
    _ ≤ A*(A*(∫ t in (-α)..α, |T t|^2*Y t)) := mul_le_mul_of_nonneg_left hRemez hA.le
    _ ≤ A*(A*(A*I)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hClip' hA.le) hA.le
    _ = A^3*I := by ring
    _ ≤ D*R := (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq (by dsimp only [D]; ring)

end
end PersymmetricExtremals
