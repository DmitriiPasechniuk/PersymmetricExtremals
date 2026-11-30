import PersymmetricExtremals.Jacobi.AppendixChristoffelShiftRates

namespace PersymmetricExtremals

open Polynomial Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

private theorem appendix_model_degree_le_size {n m : ℕ}
    (hN : (3:ℝ)≤(n:ℝ)+1) (hm : (m:ℝ)≤((n:ℝ)+1)/2+1) : m≤n+1 := by
  have h : (m:ℝ)≤(n:ℝ)+1 := by linarith only [hN,hm]
  exact_mod_cast h

/-- (A.20) for the shifted model, using its Christoffel baseline. -/
theorem appendix_model_christoffel_mass_rates {β : ℝ} (hβ : -1<β) :
    ∃ C₀>0, ∃ C>0, ∃ N₀≥(3:ℝ), ∀ n m : ℕ,
      N₀≤(n:ℝ)+1 → 0<m → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      let M := shiftedModelMeasure hβ n
      let y := (shiftedNodes hβ n).value 0
      let Λ := M.christoffelValue m y
      let R := M.christoffelMinimizer m y
      ∀ i : Fin (n+1),
      ∀ x∈uIcc ((shiftedNodes hβ n).value i) ((articleNodes β hβ (n+1)).value i),
        let w := appendixPolynomialWeight hβ i
        let κ := (appendixPairEdgeIndex i:ℝ)
        let k := (i.val:ℝ)+1
        (i∉appendixChristoffelCentral hβ n →
          w*(R.eval x)^2≤C₀*Λ^2*m/N ∧ C₀*Λ^2*m/N≤C*Λ/(N*m) ∧
          w*|R.eval x*R.derivative.eval x|≤C₀*Λ^2*m*N/κ ∧
          C₀*Λ^2*m*N/κ≤C*Λ*N/(m*κ)) ∧
        (i∈appendixChristoffelCentral hβ n →
          w*(R.eval x)^2≤C*Λ*m/N ∧
          w*|R.eval x*R.derivative.eval x|≤C₀*Λ^2*(m:ℝ)^3*N/k ∧
          C₀*Λ^2*(m:ℝ)^3*N/k≤C*Λ*m*N/k) := by
  obtain ⟨_,L,_,hL,hBaseline⟩ := appendix_model_christoffel_baseline hβ
  obtain ⟨C₀,hC₀,C,hC,N₀,hN₀,hMass⟩ :=
    appendix_christoffel_mass_rates hβ (appendix_model_christoffel_polynomial_bounds hβ) hL
  refine ⟨C₀,hC₀,C,hC,N₀,hN₀,?_⟩
  intro n m hN hm hmHalf
  have hmN := appendix_model_degree_le_size (hN₀.trans hN) hmHalf
  exact hMass n m hN hm hmHalf (hBaseline n m hm hmN hmHalf).2

/-- (A.21) for the shifted model, with the printed central and far sums. -/
theorem appendix_model_christoffel_squared_norm_shift {β : ℝ} (hβ : -1<β) :
    ∃ C₀>0, ∃ C>0, ∃ N₀≥(3:ℝ), ∀ n m : ℕ,
      N₀≤(n:ℝ)+1 → 0<m → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      let M := shiftedModelMeasure hβ n
      let y := (shiftedNodes hβ n).value 0
      let Λ := M.christoffelValue m y
      let R := M.christoffelMinimizer m y
      (∑ i : Fin (n+1), appendixPolynomialWeight hβ i*
        |(R.eval ((articleNodes β hβ (n+1)).value i))^2-
          (R.eval ((shiftedNodes hβ n).value i))^2|)≤C₀*Λ*appendixChristoffelShiftTerms hβ n m ∧
      C₀*Λ*appendixChristoffelShiftTerms hβ n m≤C*Λ/(N*m) := by
  obtain ⟨_,L,_,hL,hBaseline⟩ := appendix_model_christoffel_baseline hβ
  obtain ⟨C₀,hC₀,C,hC,N₀,hN₀,hShift⟩ :=
    appendix_christoffel_squared_norm_shift hβ (appendix_model_christoffel_polynomial_bounds hβ) hL
  refine ⟨C₀,hC₀,C,hC,N₀,hN₀,?_⟩
  intro n m hN hm hmHalf
  have hmN := appendix_model_degree_le_size (hN₀.trans hN) hmHalf
  exact hShift n m hN hm hmHalf (hBaseline n m hm hmN hmHalf).2

/-- The top-node derivative and evaluation shift for the model minimizer. -/
theorem appendix_model_christoffel_top_node_shift {β : ℝ} (hβ : -1<β) :
    ∃ a b C E : ℝ, 0<a ∧ 0<b ∧ 0<C ∧ 0<E ∧ ∃ N₀≥(3:ℝ),
      (∀ n : ℕ, let N := (n:ℝ)+1
        a/N≤N*appendixPolynomialWeight hβ (0:Fin (n+1)) ∧
        N*appendixPolynomialWeight hβ (0:Fin (n+1))≤b/N) ∧
      ∀ n m : ℕ, N₀≤(n:ℝ)+1 → 0<m → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      let M := shiftedModelMeasure hβ n
      let y := (shiftedNodes hβ n).value 0
      let Λ := M.christoffelValue m y
      let R := M.christoffelMinimizer m y
      let z₀ := (shiftedNodes hβ n).value 0
      let z := (articleNodes β hβ (n+1)).value 0
      (∀ x∈uIcc z₀ z, |R.derivative.eval x|≤C*Λ*(m:ℝ)^(3/2:ℝ)*N^(5/2:ℝ) ∧
        |R.derivative.eval x|≤C*N^(5/2:ℝ)) ∧
      |R.eval z-R.eval z₀|≤C*N^(5/2:ℝ)*|z-z₀| ∧
      C*N^(5/2:ℝ)*|z-z₀|≤E/N^2 := by
  obtain ⟨_,L,_,hL,hBaseline⟩ := appendix_model_christoffel_baseline hβ
  obtain ⟨a,b,C,E,ha,hb,hC,hE,N₀,hN₀,hW,hShift⟩ :=
    appendix_christoffel_top_node_shift hβ (appendix_model_christoffel_polynomial_bounds hβ) hL
  refine ⟨a,b,C,E,ha,hb,hC,hE,N₀,hN₀,hW,?_⟩
  intro n m hN hm hmHalf
  have hmN := appendix_model_degree_le_size (hN₀.trans hN) hmHalf
  exact hShift n m hN hm hmHalf (hBaseline n m hm hmN hmHalf).2

end
end PersymmetricExtremals
