import PersymmetricExtremals.Chains.SineContinuum.PeriodCertificateRecurrence
import PersymmetricExtremals.Chains.SineContinuum.PeriodIntegerMoments
import PersymmetricExtremals.Chains.SineContinuum.PeriodIntegerProductCertificate

/-! Exact grouped moments of four periods from the same six checked polynomials. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MvPolynomial MeasureTheory Real Set

def periodWeightedPolynomialValue (P : PeriodRatPolynomial) (z : ℝ) : ℝ :=
  sqrt z*periodPolynomialEval z (log 2) P

def periodWeightedPolynomialIntegral (P : PeriodRatPolynomial) : ℝ :=
  ∫ z in Ioo (0:ℝ) 1, periodWeightedPolynomialValue P z

theorem periodWeightedPolynomial_from_witness (P : PeriodRatPolynomial) (terms : PeriodTerms)
    {D : ℚ} (hD : 0 < D) (hPoly : periodTermsPolynomial terms = C D*P)
    (B : ℕ) (hB : ∀ t ∈ terms, t.1.logTwo < B) :
    IntegrableOn (periodWeightedPolynomialValue P) (Ioo (0:ℝ) 1) ∧
      periodWeightedPolynomialIntegral P =
        ∑ b ∈ Finset.range B, ((periodTermsMomentCoefficient b terms/D:ℚ):ℝ)*log (2:ℝ)^b := by
  have hd : (0:ℝ) < (D:ℝ) := Rat.cast_pos.mpr hD
  have hc (z : ℝ) : periodPolynomialEval z (log 2) (C D) = (D:ℝ) := by
    simp [periodPolynomialEval]
  have hp (z : ℝ) : sqrt z*periodPolynomialEval z (log 2) (periodTermsPolynomial terms) =
      (D:ℝ)*periodWeightedPolynomialValue P z := by
    rw [hPoly,map_mul,hc,periodWeightedPolynomialValue]
    ring
  have hI := periodTerms_weighted_integrable terms
  simp_rw [hp] at hI
  constructor
  · have h' := hI.const_mul ((D:ℝ)⁻¹)
    simpa [IntegrableOn,← mul_assoc,inv_mul_cancel₀ hd.ne'] using h'
  · have hI' := periodTerms_weighted_integral_at_degree terms B hB
    simp_rw [hp,integral_const_mul] at hI'
    change (D:ℝ)*periodWeightedPolynomialIntegral P = _ at hI'
    apply (mul_left_cancel₀ hd.ne')
    rw [hI',Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    push_cast
    field_simp [hd.ne']

def periodIntegerWitnessCoefficient (momentDenominator : ℕ) (polynomialDenominator : ℚ)
    (numerators : ℕ → ℤ) (b : ℕ) : ℚ :=
  ((numerators b:ℚ)/(momentDenominator:ℚ))/polynomialDenominator

theorem periodWeightedPolynomial_from_integer_witness (P : PeriodRatPolynomial)
    (terms : PeriodTermsOver ℤ) {D : ℚ} (hD : 0 < D)
    (hPoly : periodIntegerPolynomial terms = C D*P)
    (degree logDegree B : ℕ) {momentDenominator : ℕ}
    (hMomentDenominator : momentDenominator = periodMomentCommonDenominator degree logDegree)
    (hDegree : ∀ t ∈ terms, t.1.z < degree ∧ t.1.logZ ≤ logDegree ∧ t.1.logTwo < B)
    (numerators : ℕ → ℤ)
    (hNumerators : ∀ b < B, periodIntegerGroupedMoment momentDenominator b terms = numerators b) :
    IntegrableOn (periodWeightedPolynomialValue P) (Ioo (0:ℝ) 1) ∧
      periodWeightedPolynomialIntegral P = ∑ b ∈ Finset.range B,
        (periodIntegerWitnessCoefficient momentDenominator D numerators b:ℝ)*log (2:ℝ)^b := by
  let ratTerms := periodTermsMap (Int.castRingHom ℚ) terms
  have hB : ∀ t ∈ ratTerms, t.1.logTwo < B := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨r,hr,he⟩
    subst t
    exact (hDegree r hr).2.2
  obtain ⟨hI,hIntegral⟩ := periodWeightedPolynomial_from_witness P ratTerms hD hPoly B hB
  refine ⟨hI,hIntegral.trans ?_⟩
  apply Finset.sum_congr rfl
  intro b hb
  have hNe : momentDenominator ≠ 0 :=
    hMomentDenominator.symm ▸ periodMomentCommonDenominator_ne_zero degree logDegree
  have hDiv : ∀ t ∈ terms, periodIntegerMomentDenominator t.1 ∣ momentDenominator := by
    intro t ht
    rw [hMomentDenominator]
    exact periodIntegerMomentDenominator_dvd_common (hDegree t ht).1 (hDegree t ht).2.1
  have hMoment := periodIntegerGroupedMoment_div momentDenominator b terms hNe hDiv
  rw [hNumerators b (Finset.mem_range.mp hb)] at hMoment
  change (((periodTermsMomentCoefficient b ratTerms)/D:ℚ):ℝ)*log (2:ℝ)^b =
    (periodIntegerWitnessCoefficient momentDenominator D numerators b:ℝ)*log (2:ℝ)^b
  rw [← hMoment,periodIntegerWitnessCoefficient]

private def periodicModeCoefficient (n i : ℕ) : ℚ :=
  periodRatCoefficient n i*((i:ℚ)+1/2)

def periodBasisGroupedMoment (base : ℕ → ℚ) (weighted : ℕ → ℕ → ℚ) (n b : ℕ) : ℚ :=
  2*(-1:ℚ)^n*base b -
    2*(∑ i ∈ Finset.range (n+1), periodicModeCoefficient n i*weighted i b)

theorem periodWeightedPolynomialIntegral_from_basis
    (B n : ℕ) (base : ℕ → ℚ) (weighted : ℕ → ℕ → ℚ)
    (hIBase : IntegrableOn (periodWeightedPolynomialValue periodRatProductBase) (Ioo (0:ℝ) 1))
    (hIWeighted : ∀ i ≤ n, IntegrableOn (periodWeightedPolynomialValue (periodRatWeightedJ i)) (Ioo (0:ℝ) 1))
    (hBase : periodWeightedPolynomialIntegral periodRatProductBase =
      ∑ b ∈ Finset.range B, (base b:ℝ)*log (2:ℝ)^b)
    (hWeighted : ∀ i ≤ n, periodWeightedPolynomialIntegral (periodRatWeightedJ i) =
      ∑ b ∈ Finset.range B, (weighted i b:ℝ)*log (2:ℝ)^b) :
    periodWeightedPolynomialIntegral (periodRatWeightProduct n) =
      ∑ b ∈ Finset.range B, (periodBasisGroupedMoment base weighted n b:ℝ)*log (2:ℝ)^b := by
  let v := periodWeightedPolynomialValue periodRatProductBase
  let w (i : ℕ) := periodWeightedPolynomialValue (periodRatWeightedJ i)
  let c (i : ℕ) : ℝ := (periodicModeCoefficient n i:ℚ)
  let c₀ : ℝ := (2*(-1:ℚ)^n:ℚ)
  have hEvery (z : ℝ) : periodWeightedPolynomialValue (periodRatWeightProduct n) z =
      c₀*v z-2*∑ i ∈ Finset.range (n+1), c i*w i z := by
    dsimp only [v,w,c,c₀]
    unfold periodWeightedPolynomialValue periodicModeCoefficient
    rw [periodRatWeightProduct_expansion]
    have hCast (r : ℚ) : (Rat.castHom ℝ) r = (r:ℝ) := rfl
    simp only [map_sub,map_mul,map_sum,map_ofNat,periodPolynomialEval,coe_eval₂Hom,eval₂_C,hCast]
    rw [mul_sub, mul_left_comm (sqrt z) 2, Finset.mul_sum]
    congr 1
    · push_cast
      ring
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
  have hIW (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      IntegrableOn (fun z => c i*w i z) (Ioo (0:ℝ) 1) :=
    (hIWeighted i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).const_mul _
  have hIS := integrable_finsetSum (Finset.range (n+1)) hIW
  unfold periodWeightedPolynomialIntegral
  simp_rw [hEvery]
  rw [integral_sub (hIBase.const_mul _) (hIS.const_mul _),
    integral_const_mul,integral_const_mul,integral_finsetSum _ hIW]
  simp_rw [integral_const_mul]
  change c₀*periodWeightedPolynomialIntegral periodRatProductBase -
    2*(∑ i ∈ Finset.range (n+1), c i*periodWeightedPolynomialIntegral (periodRatWeightedJ i)) = _
  rw [hBase]
  have hSum :
      (∑ i ∈ Finset.range (n+1), c i*periodWeightedPolynomialIntegral (periodRatWeightedJ i)) =
        ∑ b ∈ Finset.range B, (∑ i ∈ Finset.range (n+1), c i*(weighted i b:ℝ))*log (2:ℝ)^b := by
    calc
      _ = ∑ i ∈ Finset.range (n+1), ∑ b ∈ Finset.range B, c i*(weighted i b:ℝ)*log (2:ℝ)^b := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hWeighted i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),Finset.mul_sum]
        simp only [mul_assoc]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
  rw [hSum]
  dsimp only [c,c₀]
  unfold periodBasisGroupedMoment
  push_cast
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring

def periodLogPolynomialLower (B : ℕ) (coefficients : ℕ → ℚ) : ℚ :=
  ∑ b ∈ Finset.range B, min (coefficients b*periodRatLogLower^b) (coefficients b*periodRatLogUpper^b)

def periodLogPolynomialUpper (B : ℕ) (coefficients : ℕ → ℚ) : ℚ :=
  ∑ b ∈ Finset.range B, max (coefficients b*periodRatLogLower^b) (coefficients b*periodRatLogUpper^b)

theorem periodLogPolynomial_bounds (B : ℕ) (coefficients : ℕ → ℚ) :
    (periodLogPolynomialLower B coefficients:ℝ) ≤
      (∑ b ∈ Finset.range B, (coefficients b:ℝ)*log (2:ℝ)^b) ∧
    (∑ b ∈ Finset.range B, (coefficients b:ℝ)*log (2:ℝ)^b) ≤
      (periodLogPolynomialUpper B coefficients:ℝ) := by
  obtain ⟨hPos,hLo,hHi⟩ := period_log_constant_bounds
  have h (b : ℕ) := period_mul_bounds_of_interval (c:=(coefficients b:ℝ))
    (pow_le_pow_left₀ hPos hLo b) (pow_le_pow_left₀ (hPos.trans hLo) hHi b)
  unfold periodLogPolynomialLower periodLogPolynomialUpper
  push_cast
  exact ⟨Finset.sum_le_sum (fun b _ => (h b).1),Finset.sum_le_sum (fun b _ => (h b).2)⟩

theorem periodTruncatedMoment_bounds_from_polynomial
    (B n : ℕ) (coefficients : ℕ → ℚ)
    (h : periodWeightedPolynomialIntegral (periodRatWeightProduct n) =
      ∑ b ∈ Finset.range B, (coefficients b:ℝ)*log (2:ℝ)^b) :
    (periodLogPolynomialLower B coefficients:ℝ) ≤
      (∫ z in Ioo (0:ℝ) 1, sqrt z*periodWeightProductTruncated n z) ∧
    (∫ z in Ioo (0:ℝ) 1, sqrt z*periodWeightProductTruncated n z) ≤
      (periodLogPolynomialUpper B coefficients:ℝ) := by
  have h' : (∫ z in Ioo (0:ℝ) 1, sqrt z*periodWeightProductTruncated n z) =
      ∑ b ∈ Finset.range B, (coefficients b:ℝ)*log (2:ℝ)^b := by
    simpa only [periodWeightedPolynomialIntegral,periodWeightedPolynomialValue,periodRatWeightProduct_eval] using h
  rw [h']
  exact periodLogPolynomial_bounds B coefficients

end

end PersymmetricExtremals.Chains.SineContinuum
