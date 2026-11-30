import PersymmetricExtremals.Chains.SineContinuum.PeriodRationalPolynomials

/-! Common rational polynomials used to certify all four periods. -/

namespace PersymmetricExtremals.Chains.SineContinuum

open MvPolynomial

noncomputable def periodRatProductBase : PeriodRatPolynomial :=
  periodRatTruncatedS*periodRatTruncatedA^2*periodRatTruncatedB^2

noncomputable def periodRatWeightedJ (i : ℕ) : PeriodRatPolynomial :=
  periodRatProductBase*periodRatCoordinateX*periodRatJTruncated i

theorem periodRatWeightedJ_succ (i : ℕ) :
    periodRatWeightedJ (i+1) =
      C (1/((i:ℚ)+1))*(periodRatProductBase*periodRatCoordinateX^2) +
        C (1-1/(2*((i:ℚ)+1)))*periodRatCoordinateY*periodRatWeightedJ i := by
  simp only [periodRatWeightedJ,periodRatJTruncated]
  ring

theorem periodRatWeightProduct_expansion (n : ℕ) :
    periodRatWeightProduct n = C (2*(-1:ℚ)^n)*periodRatProductBase -
      2*(∑ i ∈ Finset.range (n+1), C (periodRatCoefficient n i*((i:ℚ)+1/2))*periodRatWeightedJ i) := by
  change periodRatProductBase*periodRatBracket n = _
  rw [periodRatBracket,mul_sub,mul_comm periodRatProductBase (C (2*(-1:ℚ)^n))]
  congr 1
  calc
    _ = 2*((periodRatProductBase*periodRatCoordinateX) *
      ∑ i ∈ Finset.range (n+1), C (periodRatCoefficient n i*((i:ℚ)+1/2))*periodRatJTruncated i) := by ring
    _ = _ := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      unfold periodRatWeightedJ
      ring

theorem periodRatWeightedJ_scaled_zero (baseDen initialDen : ℚ) :
    C (baseDen*initialDen)*periodRatWeightedJ 0 =
      (C baseDen*periodRatProductBase*periodRatCoordinateX)*(C initialDen*periodRatJTruncated 0) := by
  simp only [periodRatWeightedJ,map_mul]
  ring

/-- With denominator `d` for the previous weighted moment,
the next recurrence can be checked entirely over integer coefficients. -/
theorem periodRatWeightedJ_scaled_step (i d baseDen : ℕ) (hd : baseDen ∣ d) :
    C (2*((i:ℚ)+1)*(d:ℚ))*periodRatWeightedJ (i+1) =
      C (2*((d/baseDen:ℕ):ℚ))*(C (baseDen:ℚ)*periodRatProductBase*periodRatCoordinateX^2) +
        C (2*(i:ℚ)+1)*periodRatCoordinateY*(C (d:ℚ)*periodRatWeightedJ i) := by
  have h : (i:ℚ)+1 ≠ 0 := by positivity
  have hd' : ((d/baseDen:ℕ):ℚ)*(baseDen:ℚ) = (d:ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hd)
  have h₁ : (2*((i:ℚ)+1)*(d:ℚ))*(1/((i:ℚ)+1)) =
      (2*((d/baseDen:ℕ):ℚ))*(baseDen:ℚ) := by
    rw [mul_assoc (2:ℚ) (((d/baseDen:ℕ):ℚ)) (baseDen:ℚ),hd']
    field_simp [h]
  have h₂ : (2*((i:ℚ)+1)*(d:ℚ))*(1-1/(2*((i:ℚ)+1))) =
      (2*(i:ℚ)+1)*(d:ℚ) := by
    field_simp [h]
    ring
  calc
    _ = C ((2*((i:ℚ)+1)*(d:ℚ))*(1/((i:ℚ)+1)))*
          (periodRatProductBase*periodRatCoordinateX^2) +
        C ((2*((i:ℚ)+1)*(d:ℚ))*(1-1/(2*((i:ℚ)+1))))*
          periodRatCoordinateY*periodRatWeightedJ i := by
      rw [periodRatWeightedJ_succ]
      simp only [map_mul]
      ring
    _ = _ := by
      rw [h₁,h₂]
      simp only [map_mul]
      ring

end PersymmetricExtremals.Chains.SineContinuum
