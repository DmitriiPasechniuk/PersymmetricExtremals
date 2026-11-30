import PersymmetricExtremals.Chains.SineContinuum.PeriodTruncation

/-! Exact telescoping and the period-product error majorant in §6.7. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set

def periodWeightProduct (n : ℕ) (z : ℝ) : ℝ :=
  sqrt (1-z/2)*hypergeometricF (z/2)^2*(π*hypergeometricF (1-z/2))^2*periodBracket n z

def periodWeightProductTruncated (n : ℕ) (z : ℝ) : ℝ :=
  periodSqrtPartial z*periodRegularPartial z^2*periodLogarithmicPartial z^2*periodBracketTruncated n z

def periodWeightProductError (n : ℕ) (z : ℝ) : ℝ :=
  periodDPlus^4*periodLambda z^2*((periodEpsilonS+
    (2*periodEpsilonA/periodDPlus)*(1+periodLambda z))*periodBracketMajorant n z+
    2*periodModeWeight n*periodEpsilonLog)

theorem periodWeightProduct_telescope (n : ℕ) (z : ℝ) :
    let S := sqrt (1-z/2)
    let A := hypergeometricF (z/2)
    let B := π*hypergeometricF (1-z/2)
    let M := periodBracket n z
    let St := periodSqrtPartial z
    let At := periodRegularPartial z
    let Bt := periodLogarithmicPartial z
    let Mt := periodBracketTruncated n z
    periodWeightProduct n z-periodWeightProductTruncated n z =
      (S-St)*A^2*B^2*M+St*(A^2-At^2)*B^2*M+St*At^2*(B^2-Bt^2)*M+St*At^2*Bt^2*(M-Mt) := by
  dsimp only [periodWeightProduct,periodWeightProductTruncated]
  ring

theorem periodWeightProduct_square_errors {z : ℝ} (hz : z ∈ Ioc 0 1) :
    |hypergeometricF (z/2)^2-periodRegularPartial z^2| ≤ 2*periodDPlus*periodEpsilonA ∧
    |(π*hypergeometricF (1-z/2))^2-periodLogarithmicPartial z^2| ≤
      2*periodDPlus*periodLambda z^2*periodEpsilonA := by
  obtain ⟨⟨hAt,hAA,hA⟩,⟨hBt,hBB,hB⟩,_⟩ := period_factor_bounds hz
  have hAe : hypergeometricF (z/2)-periodRegularPartial z ≤ periodEpsilonA :=
    (period_regular_tail hz).2
  have hBe : π*hypergeometricF (1-z/2)-periodLogarithmicPartial z ≤ periodEpsilonA*periodLambda z := by
    simpa only [periodEpsilonA,periodLambda,periodL,one_div,log_inv] using (period_logarithmic_tail hz).2
  constructor
  · rw [sq_sub_sq,mul_comm,abs_mul,abs_of_nonneg (sub_nonneg.mpr hAA),
      abs_of_nonneg (add_nonneg (hAt.trans hAA) hAt)]
    calc
      _ ≤ periodEpsilonA*(2*periodDPlus) := by
        apply mul_le_mul hAe (by linarith only [hAA,hA]) (by linarith only [hAt,hAA])
        exact (sub_nonneg.mpr hAA).trans hAe
      _ = _ := by ring
  · rw [sq_sub_sq,mul_comm,abs_mul,abs_of_nonneg (sub_nonneg.mpr hBB),
      abs_of_nonneg (add_nonneg (hBt.trans hBB) hBt)]
    calc
      _ ≤ (periodEpsilonA*periodLambda z)*(2*(periodDPlus*periodLambda z)) := by
        apply mul_le_mul hBe (by linarith only [hBB,hB]) (by linarith only [hBt,hBB])
        exact (sub_nonneg.mpr hBB).trans hBe
      _ = _ := by ring

theorem periodWeightProduct_error_coefficient {z : ℝ} (hz : z ∈ Ioc 0 1) :
    4*periodEpsilonA/periodDPlus ≤ (2*periodEpsilonA/periodDPlus)*(1+periodLambda z) := by
  have hL : 1 ≤ periodLambda z := le_of_lt ((periodLambda_bounds hz).1.trans_le (periodLambda_bounds hz).2)
  have heA : 0 ≤ periodEpsilonA := by
    have h := period_regular_tail hz
    exact h.1.trans h.2
  have hD := periodDPlus_pos
  calc
    _ = (2*periodEpsilonA/periodDPlus)*2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hL]) (by positivity)

theorem periodWeightProduct_error {z : ℝ} (hz : z ∈ Ioc 0 1) (n : ℕ) :
    |periodWeightProduct n z-periodWeightProductTruncated n z| ≤ periodWeightProductError n z := by
  let S := sqrt (1-z/2)
  let A := hypergeometricF (z/2)
  let B := π*hypergeometricF (1-z/2)
  let M := periodBracket n z
  let St := periodSqrtPartial z
  let At := periodRegularPartial z
  let Bt := periodLogarithmicPartial z
  let Mt := periodBracketTruncated n z
  let D := periodDPlus
  let L := periodLambda z
  let U := periodBracketMajorant n z
  let eS := periodEpsilonS
  let eA := periodEpsilonA
  let eL := periodEpsilonLog
  let m := periodModeWeight n
  obtain ⟨⟨hAt,hAtA,hA⟩,⟨hBt,hBtB,hB⟩,⟨hS,hSSt,hSt⟩⟩ := period_factor_bounds hz
  obtain ⟨hM,hMt,hMdiff⟩ := periodBracket_bounds hz n
  obtain ⟨hAdiff,hBdiff⟩ := periodWeightProduct_square_errors hz
  change 0 ≤ At at hAt
  change At ≤ A at hAtA
  change A ≤ D at hA
  change 0 ≤ Bt at hBt
  change Bt ≤ B at hBtB
  change B ≤ D*L at hB
  change 0 < S at hS
  change S ≤ St at hSSt
  change St ≤ 1 at hSt
  change |M| ≤ U at hM
  change |M-Mt| ≤ 2*m*eL at hMdiff
  change |A^2-At^2| ≤ 2*D*eA at hAdiff
  change |B^2-Bt^2| ≤ 2*D*L^2*eA at hBdiff
  have hSdiff : |S-St| ≤ eS := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hSSt)]
    exact (period_sqrt_tail hz).2
  have hD : 0 < D := periodDPlus_pos
  have hL1 : 1 ≤ L := le_of_lt ((periodLambda_bounds hz).1.trans_le (periodLambda_bounds hz).2)
  have hL : 0 ≤ L := zero_le_one.trans hL1
  have hU : 0 ≤ U := (abs_nonneg M).trans hM
  have heA : 0 ≤ eA := by
    have h := period_regular_tail hz
    exact h.1.trans h.2
  have heS : 0 ≤ eS := by
    have h := period_sqrt_tail hz
    exact h.1.trans h.2
  have hSt0 := hS.le.trans hSSt
  have hA0 := hAt.trans hAtA
  have hB0 := hBt.trans hBtB
  have hAtD := hAtA.trans hA
  have hBtD := hBtB.trans hB
  have h₁ : |(S-St)*A^2*B^2*M| ≤ eS*D^2*(D*L)^2*U := by
    simp only [abs_mul,abs_pow,abs_of_nonneg hA0,abs_of_nonneg hB0]
    gcongr
  have h₂ : |St*(A^2-At^2)*B^2*M| ≤ 1*(2*D*eA)*(D*L)^2*U := by
    simp only [abs_mul,abs_pow,abs_of_nonneg hSt0,abs_of_nonneg hB0]
    gcongr
  have h₃ : |St*At^2*(B^2-Bt^2)*M| ≤ 1*D^2*(2*D*L^2*eA)*U := by
    simp only [abs_mul,abs_pow,abs_of_nonneg hSt0,abs_of_nonneg hAt]
    gcongr
  have h₄ : |St*At^2*Bt^2*(M-Mt)| ≤ 1*D^2*(D*L)^2*(2*m*eL) := by
    simp only [abs_mul,abs_pow,abs_of_nonneg hSt0,abs_of_nonneg hAt,abs_of_nonneg hBt]
    gcongr
  rw [periodWeightProduct_telescope n z]
  change |(S-St)*A^2*B^2*M+St*(A^2-At^2)*B^2*M+
      St*At^2*(B^2-Bt^2)*M+St*At^2*Bt^2*(M-Mt)| ≤ _
  have hcoef : 4*eA/D ≤ (2*eA/D)*(1+L) := periodWeightProduct_error_coefficient hz
  calc
    _ ≤ |(S-St)*A^2*B^2*M|+|St*(A^2-At^2)*B^2*M|+
        |St*At^2*(B^2-Bt^2)*M|+|St*At^2*Bt^2*(M-Mt)| :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ eS*D^2*(D*L)^2*U + 1*(2*D*eA)*(D*L)^2*U +
        1*D^2*(2*D*L^2*eA)*U + 1*D^2*(D*L)^2*(2*m*eL) := by linarith only [h₁,h₂,h₃,h₄]
    _ = D^4*L^2*((eS+4*eA/D)*U+2*m*eL) := by field_simp [hD.ne']; ring
    _ ≤ D^4*L^2*((eS+2*eA/D*(1+L))*U+2*m*eL) := by gcongr
    _ = _ := rfl

end

end PersymmetricExtremals.Chains.SineContinuum
