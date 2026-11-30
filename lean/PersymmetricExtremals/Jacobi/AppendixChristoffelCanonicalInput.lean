import PersymmetricExtremals.Jacobi.AppendixChristoffelLocalRates

namespace PersymmetricExtremals

open Polynomial Real Set PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- Extract the target rates from the joint value, derivative and top bounds of A.12. -/
theorem appendix_canonical_christoffel_bounds_of_joint {β : ℝ} (hβ : -1<β) {C : ℝ} (hC : 0<C)
    (hJoint : ∀ n : ℕ, ∀ j : Fin (n+1), j.val≤(n+1)/2+1 →
      let p₀ := shiftedModelPolynomial hβ n j
      let p := (appendixTargetMeasure hβ n).orthogonalPolynomial j
      let z₀ := (shiftedNodes hβ n).value
      let z := (articleNodes β hβ (n+1)).value
      let N := (n:ℝ)+1
      (∀ i : Fin (n+1), ∀ x∈uIcc (z₀ i) (z i),
        let r := sqrt (N*appendixPolynomialWeight hβ i)
        let κ := (appendixPairEdgeIndex i:ℝ)
        r*(|p₀.eval x|+|p.eval x|)≤C ∧
          r*(|p₀.derivative.eval x|+|p.derivative.eval x|)≤C*N^2/κ) ∧
      |p.eval (z 0)|≤C*sqrt ((j.val:ℝ)+1)) :
    AppendixCanonicalChristoffelBounds hβ := by
  refine ⟨C,hC,?_⟩
  intro n j hj M p
  have hj' : j.val≤(n+1)/2+1 := by
    have hR : (2:ℝ)*(j.val:ℝ)≤(n:ℝ)+1+2 := by linarith only [hj]
    have hNat : 2*j.val≤n+1+2 := by exact_mod_cast hR
    omega
  have hp : p=M.orthogonalPolynomial j := normalizedLeading_eq_orthogonalPolynomial M j
  obtain ⟨hSegment,hTop⟩ := hJoint n j hj'
  rw [hp]
  refine ⟨hTop,?_⟩
  intro i x hx N s
  let p₀ := shiftedModelPolynomial hβ n j
  have hs : 0≤s := sqrt_nonneg _
  have ⟨hV,hD⟩ := hSegment i x hx
  constructor
  · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg (p₀.eval x))) hs).trans hV
  · exact (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (abs_nonneg (p₀.derivative.eval x))) hs).trans hD

end
end PersymmetricExtremals
