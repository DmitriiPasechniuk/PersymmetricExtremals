import PersymmetricExtremals.Jacobi.AppendixGapRatioError
import PersymmetricExtremals.Jacobi.AppendixWeightRateSums
import PersymmetricExtremals.Jacobi.AppendixModelPolynomialWeight

namespace PersymmetricExtremals

open Real PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- A uniform upper bound for every model spectral weight. -/
theorem appendix_model_weight_upper {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      appendixPolynomialWeight hβ i≤C/((n:ℝ)+1) := by
  obtain ⟨_,C,_,hC,hWeight⟩ := appendix_cosine_and_canonical_weight_profiles hβ
  refine ⟨C,hC,?_⟩
  intro n i
  let N := (n:ℝ)+1
  let L := ((i.val:ℝ)+1)/N
  let R := (appendixFarIndex i:ℝ)/N
  have hN : 0<N := by dsimp only [N]; positivity
  have hL : L≤1 := (div_le_one hN).mpr (by
    dsimp only [N]
    have H : (i.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    linarith only [H])
  have hR : R≤1 := (div_le_one hN).mpr (by
    dsimp only [N]
    exact_mod_cast Nat.sub_le (n+1) i.val)
  have hp : R^(β+3/2)≤1 := rpow_le_one (by dsimp only [R]; positivity) hR (by linarith only [hβ])
  have hν : appendixNodeWeightProfile β n i≤1/N := by
    change (1/N)*L*R^(β+3/2)≤1/N
    calc
      _ ≤ ((1/N)*1)*1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hL (by positivity)) hp (by dsimp only [R]; positivity) (by positivity)
      _ = _ := by simp only [mul_one]
  exact ((hWeight n i).2.1).trans ((mul_le_mul_of_nonneg_left hν hC.le).trans_eq (by ring))

/-- The normalization of the concrete reweighting differs from 1 by at most (C/N). -/
theorem appendix_weight_normalization_rate {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ,
      let S₀ := shiftedNodes hβ n
      let S := articleNodes β hβ (n+1)
      let Z := ∑ i : Fin (n+1), appendixPolynomialWeight hβ i*S₀.gapRatio S i
      |Z⁻¹-1|≤C/((n:ℝ)+1) := by
  obtain ⟨A,hA,hRate⟩ := appendix_gap_ratio_sub_one_far hβ
  obtain ⟨D,hD,hUniform⟩ := appendix_gap_ratio_uniform hβ
  obtain ⟨B,hB,hSum⟩ := appendix_weight_rate_sum
  obtain ⟨K,hK,hUpper⟩ := appendix_model_weight_upper hβ
  refine ⟨(K*A*B)/exp (-D),by positivity,?_⟩
  intro n
  let N := (n:ℝ)+1
  let S₀ := shiftedNodes hβ n
  let S := articleNodes β hβ (n+1)
  let θ (i : Fin (n+1)) := S₀.gapRatio S i
  let w (i : Fin (n+1)) := appendixPolynomialWeight hβ i
  let Z := ∑ i : Fin (n+1), w i*θ i
  have hN : 0<N := by dsimp only [N]; positivity
  have hw (i : Fin (n+1)) : 0<w i :=
    (Finite.spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).property.1 i
  have hMass : (∑ i : Fin (n+1), w i)=1 :=
    (Finite.spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).property.2
  have hZLo : exp (-D)≤Z := by
    calc
      _ = (∑ i : Fin (n+1), w i)*exp (-D) := by rw [hMass,one_mul]
      _ = ∑ i : Fin (n+1), w i*exp (-D) := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hUniform n i).1 (hw i).le
  have hZ : 0<Z := (exp_pos _).trans_le hZLo
  have hEq : Z-1=∑ i : Fin (n+1), w i*(θ i-1) := by
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,hMass]
  have hθ (i : Fin (n+1)) : |θ i-1|≤A*appendixWeightRate (appendixFarIndex i) := by
    exact (hRate n i).trans_eq (by dsimp only [appendixWeightRate]; ring)
  have hClose : |Z-1|≤K*A*B/N := by
    rw [hEq]
    calc
      _ ≤ ∑ i : Fin (n+1), |w i*(θ i-1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (n+1), (K*A/N)*appendixWeightRate (appendixFarIndex i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_pos (hw i)]
        exact (mul_le_mul (hUpper n i) (hθ i) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      _ = (K*A/N)*(∑ i : Fin (n+1), appendixWeightRate (appendixFarIndex i)) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (K*A/N)*B := mul_le_mul_of_nonneg_left (hSum n).1 (by positivity)
      _ = _ := by ring
  change |Z⁻¹-1|≤((K*A*B)/exp (-D))/N
  rw [show Z⁻¹-1= -(Z-1)/Z by field_simp [hZ.ne']; ring,abs_div,abs_neg,abs_of_pos hZ]
  calc
    _ ≤ (K*A*B/N)/Z := div_le_div_of_nonneg_right hClose hZ.le
    _ ≤ (K*A*B/N)/exp (-D) := div_le_div_of_nonneg_left (by positivity) (exp_pos _) hZLo
    _ = _ := by ring

end
end PersymmetricExtremals
