import PersymmetricExtremals.Chains.SineContinuum.PeriodPolynomialVariables
import PersymmetricExtremals.Chains.SineContinuum.PeriodTruncationProduct

/-! Rational models of the printed degree-30 truncation and its error polynomial. -/

namespace PersymmetricExtremals.Chains.SineContinuum

open MvPolynomial Real Set

def periodRatRegularFactor : ℕ → ℚ
  | 0 => 1
  | k+1 => periodRatRegularFactor k * (2*(k:ℚ)+1)^2/(8*((k:ℚ)+1)^2)

def periodRatCorrection : ℕ → ℚ
  | 0 => 0
  | k+1 => periodRatCorrection k + 2/(((k:ℚ)+1)*(2*(k:ℚ)+1))

def periodRatChooseHalf : ℕ → ℚ
  | 0 => 1
  | k+1 => periodRatChooseHalf k*(1/2-(k:ℚ))/((k:ℚ)+1)

theorem periodRatChooseHalf_eq (k : ℕ) : periodRatChooseHalf k = Ring.choose (1/2:ℚ) k := by
  induction k with
  | zero => simp [periodRatChooseHalf]
  | succ k ih =>
    have h := Ring.choose_smul_choose (1/2:ℚ) (n:=k+1) (k:=k) (Nat.le_succ k)
    rw [Nat.choose_succ_self_right, show k+1-k=1 by omega, Ring.choose_one_right,nsmul_eq_mul] at h
    push_cast at h
    have hne : (k:ℚ)+1 ≠ 0 := by positivity
    rw [periodRatChooseHalf,ih,div_eq_iff hne]
    linarith only [h]

def periodRatCoefficient (n i : ℕ) : ℚ :=
  (-1:ℚ)^i*(n.choose i : ℚ)*((n+i).choose i : ℚ)

def periodRatEpsilonA : ℚ := 2*periodRatRegularFactor 31
def periodRatEpsilonS : ℚ := |periodRatChooseHalf 31| / (2:ℚ)^30
def periodRatEpsilonL : ℚ := 1/((2:ℚ)^30*31)
def periodRatDPlus : ℚ := (∑ k ∈ Finset.range 31, periodRatRegularFactor k)+periodRatEpsilonA

def periodRatModeWeight (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (n+1), |periodRatCoefficient n i| * ((i:ℚ)+1/2)

noncomputable def periodRatTruncatedA : PeriodRatPolynomial :=
  ∑ k ∈ Finset.range 31, C (periodRatRegularFactor k)*periodRatX^k

noncomputable def periodRatTruncatedB : PeriodRatPolynomial :=
  ∑ k ∈ Finset.range 31, C (periodRatRegularFactor k)*
    (5*periodRatC+periodRatL-C (periodRatCorrection k))*periodRatX^k

noncomputable def periodRatTruncatedS : PeriodRatPolynomial :=
  ∑ k ∈ Finset.range 31, C (periodRatChooseHalf k*(-1:ℚ)^k/(2:ℚ)^k)*periodRatX^k

noncomputable def periodRatTruncatedLog : PeriodRatPolynomial :=
  -(∑ k ∈ Finset.range 30, C (1/(((k:ℚ)+1)*(2:ℚ)^(k+1)))*periodRatX^(k+1))

noncomputable def periodRatCoordinateX : PeriodRatPolynomial := 1-periodRatX
noncomputable def periodRatCoordinateY : PeriodRatPolynomial := 2*periodRatX-periodRatX^2

noncomputable def periodRatJTruncated : ℕ → PeriodRatPolynomial
  | 0 => periodRatC+periodRatL+periodRatTruncatedLog
  | i+1 => C (1/((i:ℚ)+1))*periodRatCoordinateX +
      C (1-1/(2*((i:ℚ)+1)))*periodRatCoordinateY*periodRatJTruncated i

noncomputable def periodRatBracket (n : ℕ) : PeriodRatPolynomial :=
  C (2*(-1:ℚ)^n)-2*periodRatCoordinateX*
    (∑ i ∈ Finset.range (n+1), C (periodRatCoefficient n i*((i:ℚ)+1/2))*periodRatJTruncated i)

noncomputable def periodRatWeightProduct (n : ℕ) : PeriodRatPolynomial :=
  periodRatTruncatedS * periodRatTruncatedA^2 * periodRatTruncatedB^2 * periodRatBracket n

noncomputable def periodRatLambda : PeriodRatPolynomial := 5*periodRatC+periodRatL

noncomputable def periodRatBracketMajorant (n : ℕ) : PeriodRatPolynomial :=
  2+C (2*periodRatModeWeight n)*(periodRatC+C periodRatEpsilonL+periodRatL)

noncomputable def periodRatWeightProductError (n : ℕ) : PeriodRatPolynomial :=
  C (periodRatDPlus^4)*periodRatLambda^2*
    ((C periodRatEpsilonS+C (2*periodRatEpsilonA/periodRatDPlus)*(1+periodRatLambda))*
        periodRatBracketMajorant n+C (2*periodRatModeWeight n*periodRatEpsilonL))

theorem cast_periodRatRegularFactor (k : ℕ) :
    (periodRatRegularFactor k:ℝ) = periodRegularFactor k := by
  induction k with
  | zero => norm_num [periodRatRegularFactor,periodRegularFactor,regularCoefficient_zero]
  | succ k ih =>
    have hk : (k:ℝ)+1 ≠ 0 := by positivity
    have hNext := (eq_div_iff (pow_ne_zero 2 hk)).2 (regularCoefficient_succ k)
    simp only [periodRatRegularFactor, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_add, Rat.cast_natCast, ih]
    unfold periodRegularFactor
    rw [pow_succ (2:ℝ) k, hNext]
    field_simp [hk, pow_ne_zero k (two_ne_zero : (2:ℝ)≠0)]
    ring

theorem cast_periodRatCorrection (k : ℕ) :
    (periodRatCorrection k:ℝ) = logarithmicCorrection k := by
  induction k with
  | zero => simp [periodRatCorrection,logarithmicCorrection_zero]
  | succ k ih =>
    push_cast [periodRatCorrection, ih]
    exact (logarithmicCorrection_succ k).symm

theorem cast_periodRatCoefficient (n i : ℕ) :
    (periodRatCoefficient n i:ℝ) = periodCoefficient n i := by
  unfold periodRatCoefficient periodCoefficient
  push_cast
  rfl

private theorem cast_periodRat_choose (k : ℕ) :
    (periodRatChooseHalf k:ℝ) = Ring.choose (1/2:ℝ) k := by
  rw [periodRatChooseHalf_eq]
  have h := Ring.map_choose (Rat.castHom ℝ) (1/2) k
  have he : (Rat.castHom ℝ) (1/2:ℚ) = (1/2:ℝ) := by norm_num
  rw [he] at h
  exact h

private theorem cast_periodRatEpsilonA : (periodRatEpsilonA:ℝ) = periodEpsilonA := by
  unfold periodRatEpsilonA periodEpsilonA
  push_cast [cast_periodRatRegularFactor]
  rfl

private theorem cast_periodRatEpsilonL : (periodRatEpsilonL:ℝ) = periodEpsilonLog := by
  norm_num [periodRatEpsilonL,periodEpsilonLog]

private theorem cast_periodRatEpsilonS : (periodRatEpsilonS:ℝ) = periodEpsilonS := by
  simp only [periodRatEpsilonS,periodEpsilonS,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_abs,cast_periodRat_choose]

private theorem cast_periodRatDPlus : (periodRatDPlus:ℝ) = periodDPlus := by
  simp only [periodRatDPlus,periodDPlus,Rat.cast_add,Rat.cast_sum,
    cast_periodRatRegularFactor,cast_periodRatEpsilonA]

private theorem cast_periodRatModeWeight (n : ℕ) :
    (periodRatModeWeight n:ℝ) = periodModeWeight n := by
  simp only [periodRatModeWeight,periodModeWeight,Rat.cast_sum,Rat.cast_mul,Rat.cast_abs,
    cast_periodRatCoefficient,Rat.cast_add,Rat.cast_natCast,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]

private theorem periodPolynomialEval_C (z ℓ : ℝ) (r : ℚ) :
    periodPolynomialEval z ℓ (C r) = (r:ℝ) := by
  simp [periodPolynomialEval]

private theorem periodPolynomialEval_X (z ℓ : ℝ) :
    periodPolynomialEval z ℓ periodRatX = z := by simp [periodPolynomialEval,periodRatX]

private theorem periodPolynomialEval_L (z ℓ : ℝ) :
    periodPolynomialEval z ℓ periodRatL = periodL z := by simp [periodPolynomialEval,periodRatL,periodL]

private theorem periodPolynomialEval_l (z ℓ : ℝ) :
    periodPolynomialEval z ℓ periodRatC = ℓ := by simp [periodPolynomialEval,periodRatC]

private theorem periodRatTruncatedA_eval (z : ℝ) :
    periodPolynomialEval z (log 2) periodRatTruncatedA = periodRegularPartial z := by
  simp only [periodRatTruncatedA,periodRegularPartial,map_sum,map_mul,map_pow,periodPolynomialEval_C,
    periodPolynomialEval_X,cast_periodRatRegularFactor]

private theorem periodRatTruncatedB_eval (z : ℝ) :
    periodPolynomialEval z (log 2) periodRatTruncatedB = periodLogarithmicPartial z := by
  simp only [periodRatTruncatedB,periodLogarithmicPartial,map_sum,map_mul,map_pow,map_sub,
    map_add,map_ofNat,periodPolynomialEval_C,periodPolynomialEval_X,periodPolynomialEval_L,
    periodPolynomialEval_l,cast_periodRatRegularFactor,cast_periodRatCorrection,periodL,one_div,log_inv]

private theorem periodRatTruncatedS_eval (z : ℝ) :
    periodPolynomialEval z (log 2) periodRatTruncatedS = periodSqrtPartial z := by
  simp only [periodRatTruncatedS,map_sum,map_mul,map_pow,periodPolynomialEval_C,periodPolynomialEval_X,
    Rat.cast_div,Rat.cast_mul,Rat.cast_pow,cast_periodRat_choose,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat]
  change _ = ∑ k ∈ Finset.range 31, Ring.choose (1/2:ℝ) k*(-1:ℝ)^k*(z/2)^k
  simp_rw [div_pow]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem periodRatTruncatedLog_eval (z : ℝ) :
    periodPolynomialEval z (log 2) periodRatTruncatedLog = periodLogPartial z := by
  unfold periodRatTruncatedLog periodLogPartial
  simp only [map_neg,map_sum,map_mul,map_pow,periodPolynomialEval_C,periodPolynomialEval_X,
    Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_add,Rat.cast_ofNat,Rat.cast_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [div_pow,div_div,mul_comm ((2:ℝ)^(k+1)) ((k:ℝ)+1)]
  ring

private theorem periodRatJTruncated_eval (i : ℕ) (z : ℝ) :
    periodPolynomialEval z (log 2) (periodRatJTruncated i) = periodJTruncated i z := by
  induction i with
  | zero =>
    simp only [periodRatJTruncated,periodJTruncated,map_add,periodPolynomialEval_l,
      periodPolynomialEval_L,periodRatTruncatedLog_eval]
  | succ i ih =>
    simp only [periodRatJTruncated,periodJTruncated,periodRatCoordinateX,periodRatCoordinateY,
      periodX,periodY,map_add,map_mul,map_sub,map_one,map_pow,map_ofNat,periodPolynomialEval_C,
      periodPolynomialEval_X,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,
      Rat.cast_add,Rat.cast_ofNat,Rat.cast_one,ih]
    ring

private theorem periodRatBracket_eval (n : ℕ) (z : ℝ) :
    periodPolynomialEval z (log 2) (periodRatBracket n) = periodBracketTruncated n z := by
  simp only [periodRatBracket,periodRatCoordinateX,map_add,map_mul,map_sub,map_one,map_pow,map_ofNat,
    map_sum,periodPolynomialEval_C,periodPolynomialEval_X,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg,
    cast_periodRatCoefficient,periodRatJTruncated_eval]
  rfl

theorem periodRatWeightProduct_eval (n : ℕ) (z : ℝ) :
    periodPolynomialEval z (log 2) (periodRatWeightProduct n) = periodWeightProductTruncated n z := by
  simp only [periodRatWeightProduct,periodWeightProductTruncated,map_mul,map_pow,periodRatTruncatedS_eval,
    periodRatTruncatedA_eval,periodRatTruncatedB_eval,periodRatBracket_eval]

theorem periodRatWeightProductError_eval (n : ℕ) (z : ℝ) :
    periodPolynomialEval z (log 2) (periodRatWeightProductError n) = periodWeightProductError n z := by
  simp only [periodRatWeightProductError,periodWeightProductError,periodRatLambda,periodRatBracketMajorant,
    periodLambda,periodBracketMajorant,map_mul,map_add,map_pow,map_ofNat,map_one,periodPolynomialEval_C,
    periodPolynomialEval_l,periodPolynomialEval_L,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,
    cast_periodRatEpsilonA,cast_periodRatEpsilonL,cast_periodRatEpsilonS,cast_periodRatDPlus,
    cast_periodRatModeWeight]

end PersymmetricExtremals.Chains.SineContinuum
