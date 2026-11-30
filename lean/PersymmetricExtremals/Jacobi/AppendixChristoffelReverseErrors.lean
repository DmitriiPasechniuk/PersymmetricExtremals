import PersymmetricExtremals.Jacobi.AppendixChristoffelShiftRates
import PersymmetricExtremals.Jacobi.AppendixChristoffelWeightError

namespace PersymmetricExtremals

open Polynomial Real Set PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The target minimizer at target nodes has bounded mass also in the model weights. -/
theorem appendix_christoffel_model_weighted_target_mass {β : ℝ} (hβ : -1<β) :
    ∃ S>0, ∀ n m : ℕ, 0<m → m≤n+1 →
      let M := appendixTargetMeasure hβ n
      let y := M.node 0
      let Λ := M.christoffelValue m y
      let R := M.christoffelMinimizer m y
      (∑ i, appendixPolynomialWeight hβ i*(R.eval (M.node i))^2)≤S*Λ := by
  obtain ⟨a,b,ha,hb,hProfile⟩ := appendix_cosine_and_canonical_weight_profiles hβ
  refine ⟨b/a,div_pos hb ha,?_⟩
  intro n m hm hmN M y Λ R
  have hPoint (i : Fin (n+1)) : appendixPolynomialWeight hβ i≤(b/a)*M.weight i := by
    have hi := hProfile n i
    have h₀ : appendixPolynomialWeight hβ i≤b*appendixNodeWeightProfile β n i := hi.2.1
    let S := articleNodes β hβ (n+1)
    have hM : a*appendixNodeWeightProfile β n i≤M.weight i := by
      have h := hi.2.2.1
      change a*appendixNodeWeightProfile β n i≤(spectralWeights S (reconstructFiber S S.persymmetricWeights)).val i at h
      rwa [spectralWeights_reconstruct] at h
    calc
      _ ≤ b*appendixNodeWeightProfile β n i := h₀
      _ ≤ b*(M.weight i/a) := mul_le_mul_of_nonneg_left
        ((le_div_iff₀ ha).2 (by simpa only [mul_comm] using hM)) hb.le
      _ = _ := by ring
  have hΛ : M.polynomialSquareMass R=Λ := M.christoffelMinimizer_norm hm hmN y
  calc
    _ ≤ ∑ i, ((b/a)*M.weight i)*(R.eval (M.node i))^2 :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hPoint i) (sq_nonneg _))
    _ = (b/a)*M.polynomialSquareMass R := by
      unfold PersymmetricExtremals.Finite.DiscreteMeasure.polynomialSquareMass
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [hΛ]

/-- Both remainder sums in the exact reverse change of measure for (R^*). -/
theorem appendix_christoffel_reverse_errors {β : ℝ} (hβ : -1<β)
    (hPolynomials : AppendixCanonicalChristoffelBounds hβ) {L : ℝ} (hL : 0<L) :
    ∃ C₁ C₂ : ℝ, 0<C₁ ∧ 0<C₂ ∧ ∃ N₀≥(3:ℝ), ∀ n m : ℕ,
      N₀≤(n:ℝ)+1 → 0<m → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      let M := appendixTargetMeasure hβ n
      let y := M.node 0
      let Λ := M.christoffelValue m y
      let R := M.christoffelMinimizer m y
      let z₀ := (shiftedNodes hβ n).value
      let z := M.node
      let G := appendixSmoothedCutoffProduct hβ n
      let t (i : Fin (n+1)) := appendixCutoffWeightFactor hβ i
      Λ≤L/(m:ℝ)^2 →
      |∑ i, appendixRawWeight hβ i*(R.eval (z i))^2*((G (z₀ i)*t i)⁻¹-(G (z i))⁻¹)|≤C₁*Λ/(N*m) ∧
      |∑ i, appendixPolynomialWeight hβ i*((R.eval (z₀ i))^2-(R.eval (z i))^2)|≤C₂*Λ/(N*m) := by
  obtain ⟨X,hX,Y,hY,P,hP,hPoint⟩ := appendix_christoffel_mass_rates hβ hPolynomials hL
  obtain ⟨X',hX',Y',hY',Q,hQ,hSquared⟩ := appendix_christoffel_squared_norm_shift hβ hPolynomials hL
  obtain ⟨S,hS,hMass⟩ := appendix_christoffel_model_weighted_target_mass hβ
  obtain ⟨A,B,hA,hB,hFactor⟩ := appendix_christoffel_weight_factor_mass_error hβ
  obtain ⟨D,hD,hDisplacement⟩ := appendix_christoffel_node_error hβ
  obtain ⟨E,hE,hBracket⟩ := appendix_christoffel_inverse_cutoff_bracket hβ
  obtain ⟨G₀,hG₀,hTheta⟩ := appendix_gap_ratio_uniform hβ
  let C₁ := exp G₀*E*(A*Y+B*S+D*S)
  have hC₁ : 0<C₁ := by unfold C₁; positivity
  refine ⟨C₁,Y',hC₁,hY',max P Q,hP.trans (le_max_left _ _),?_⟩
  intro n m hThreshold hm hmHalf N M y Λ R z₀ z G t hUpper
  have hNP : P≤N := (le_max_left _ _).trans hThreshold
  have hNQ : Q≤N := (le_max_right _ _).trans hThreshold
  have hN₃ : 3≤N := hP.trans hNP
  have hN₁ : 1≤N := (by norm_num : (1:ℝ)≤3).trans hN₃
  have hN : 0<N := zero_lt_one.trans_le hN₁
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hmN' : (m:ℝ)≤N := by change (m:ℝ)≤(n:ℝ)+1; linarith only [hmHalf,hN₃]
  have hmN : m≤n+1 := by unfold N at hmN'; exact_mod_cast hmN'
  have hΛ : 0<Λ := inv_pos_of_pos (M.christoffelKernel_pos hm y)
  have hNm : 0<N*m := mul_pos hN hmR
  let u (i : Fin (n+1)) := appendixPolynomialWeight hβ i*(R.eval (z i))^2
  have hu (i : Fin (n+1)) : 0≤u i := mul_nonneg (appendix_christoffel_weight_pos hβ i).le (sq_nonneg _)
  have hM : (∑ i, u i)≤S*Λ := hMass n m hm hmN
  have hFar (i : Fin (n+1)) (hi : i∉appendixChristoffelCentral hβ n) : u i≤Y*Λ/(N*m) := by
    have h := (hPoint n m hNP hm hmHalf hUpper i (z i) right_mem_uIcc).1 hi
    exact h.1.trans h.2.1
  have hT : (∑ i, u i*|t i-1|)≤(A*Y+B*S)*Λ/(N*m) :=
    hFactor n m hm hmN R Y S Λ hY.le hS.le hΛ.le hFar hM
  let ρ := (1+log N)/N^2
  have hRho₀ : 0≤ρ := by unfold ρ; exact div_nonneg (add_nonneg zero_le_one (log_nonneg hN₁)) (sq_nonneg _)
  have hRho : ρ≤1/N := by
    calc
      _ ≤ N/N^2 := div_le_div_of_nonneg_right (by linarith only [log_le_sub_one_of_pos hN]) (sq_nonneg _)
      _ = _ := by field_simp [hN.ne']
  have hSmall (i : Fin (n+1)) : ρ*|z i-z₀ i|≤D/(N*m) := by
    have hκ : (1:ℝ)≤(appendixPairEdgeIndex i:ℝ) := by exact_mod_cast appendixPairEdgeIndex_pos i
    have hDisp : |z i-z₀ i|≤D/N^2 := (hDisplacement n i).trans (div_le_div_of_nonneg_left
      hD.le (sq_pos_of_pos hN) (le_mul_of_one_le_right (sq_nonneg N) hκ))
    calc
      _ ≤ (1/N)*(D/N^2) := mul_le_mul hRho hDisp (abs_nonneg _) (by positivity)
      _ = D/N^3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left hD.le hNm (by
        have h₁ : N*m≤N*N := mul_le_mul_of_nonneg_left hmN' hN.le
        have h₂ : N^2≤N^2*N := le_mul_of_one_le_right (sq_nonneg N) hN₁
        nlinarith only [h₁,h₂])
  have hShift : (∑ i, u i*(ρ*|z i-z₀ i|))≤D*S*Λ/(N*m) := by
    calc
      _ ≤ ∑ i, (D/(N*m))*u i := Finset.sum_le_sum (fun i _ =>
        (mul_le_mul_of_nonneg_left (hSmall i) (hu i)).trans_eq (mul_comm _ _))
      _ = (D/(N*m))*(∑ i, u i) := by rw [Finset.mul_sum]
      _ ≤ (D/(N*m))*(S*Λ) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by ring
  have hW (i : Fin (n+1)) : appendixRawWeight hβ i≤exp G₀*appendixPolynomialWeight hβ i := by
    change appendixPolynomialWeight hβ i*((shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i)≤_
    exact (mul_le_mul_of_nonneg_left (hTheta n i).2 (appendix_christoffel_weight_pos hβ i).le).trans_eq
      (mul_comm _ _)
  constructor
  · let bracket (i : Fin (n+1)) := (G (z₀ i)*t i)⁻¹-(G (z i))⁻¹
    change |∑ i, appendixRawWeight hβ i*(R.eval (z i))^2*bracket i|≤_
    calc
      _ ≤ ∑ i, |appendixRawWeight hβ i*(R.eval (z i))^2*bracket i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (exp G₀*E)*(u i*|t i-1|+u i*(ρ*|z i-z₀ i|)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (mul_nonneg (appendix_raw_weight_pos hβ i).le (sq_nonneg _))]
        calc
          _ ≤ ((exp G₀*appendixPolynomialWeight hβ i)*(R.eval (z i))^2)*
              (E*(|t i-1|+ρ*|z i-z₀ i|)) := mul_le_mul
            (mul_le_mul_of_nonneg_right (hW i) (sq_nonneg _)) (hBracket n i)
            (abs_nonneg _) (mul_nonneg (mul_nonneg (exp_pos _).le (appendix_christoffel_weight_pos hβ i).le)
              (sq_nonneg _))
          _ = _ := by unfold u; ring
      _ = (exp G₀*E)*((∑ i, u i*|t i-1|)+(∑ i, u i*(ρ*|z i-z₀ i|))) := by
        rw [←Finset.mul_sum,Finset.sum_add_distrib]
      _ ≤ (exp G₀*E)*((A*Y+B*S)*Λ/(N*m)+D*S*Λ/(N*m)) :=
        mul_le_mul_of_nonneg_left (add_le_add hT hShift) (by positivity)
      _ = _ := by unfold C₁; ring
  · calc
      _ ≤ ∑ i, |appendixPolynomialWeight hβ i*((R.eval (z₀ i))^2-(R.eval (z i))^2)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, appendixPolynomialWeight hβ i*
          |(R.eval (z i))^2-(R.eval (z₀ i))^2| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul,abs_of_pos (appendix_christoffel_weight_pos hβ i),abs_sub_comm]
      _ ≤ _ := by
        have h := hSquared n m hNQ hm hmHalf hUpper
        exact h.1.trans h.2

end
end PersymmetricExtremals
