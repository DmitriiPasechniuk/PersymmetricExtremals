import PersymmetricExtremals.Chains.SineContinuum.PeriodSeriesTails
import PersymmetricExtremals.Chains.SineContinuum.PeriodCoordinates
import PersymmetricExtremals.Chains.SineContinuum.PeriodEnclosures

/-! The concrete truncated factors and the bounds entering the period certificate. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set

def periodEpsilonLog : ℝ := 1/((2:ℝ)^30*31)

def periodEpsilonA : ℝ := 2*periodRegularFactor 31

def periodEpsilonS : ℝ := |Ring.choose (1/2:ℝ) 31|/(2:ℝ)^30

def periodDPlus : ℝ := (∑ j ∈ Finset.range 31, periodRegularFactor j)+periodEpsilonA

def periodLambda (z : ℝ) : ℝ := 5*log 2+periodL z

def periodJTruncated : ℕ → ℝ → ℝ
  | 0, z => log 2+periodL z+periodLogPartial z
  | i+1, z => periodX z/((i:ℝ)+1)+(1-1/(2*((i:ℝ)+1)))*periodY z*periodJTruncated i z

def periodModeWeight (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), |periodCoefficient n i| *((i:ℝ)+1/2)

private def periodBracketWith (J : ℕ → ℝ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  2*(-1:ℝ)^n-2*periodX z*(∑ i ∈ Finset.range (n+1),
    periodCoefficient n i*((i:ℝ)+1/2)*J i z)

def periodBracket := periodBracketWith periodJ

def periodBracketTruncated := periodBracketWith periodJTruncated

def periodBracketMajorant (n : ℕ) (z : ℝ) : ℝ :=
  2+2*periodModeWeight n*(log 2+periodEpsilonLog+periodL z)

private theorem periodL_nonneg {z : ℝ} (hz : z ∈ Ioc 0 1) : 0 ≤ periodL z :=
  neg_nonneg.mpr (log_nonpos hz.1.le hz.2)

private theorem periodX_le_one {z : ℝ} (hz : z ∈ Ioc 0 1) : periodX z ≤ 1 := by
  unfold periodX
  linarith [hz.1]

private theorem periodY_le_one (z : ℝ) : periodY z ≤ 1 :=
  (le_add_of_nonneg_right (sq_nonneg (periodX z))).trans_eq (periodY_add_X_sq z)

theorem periodJTruncated_error {z : ℝ} (hz : z ∈ Ioc 0 1) (i : ℕ) :
    |periodJ i z-periodJTruncated i z| ≤ periodEpsilonLog := by
  induction i with
  | zero =>
    have h := period_log_tail hz
    rw [periodJ_zero, periodJTruncated, show
      (log 2+periodL z+log (1-z/2))-(log 2+periodL z+periodLogPartial z) =
      log (1-z/2)-periodLogPartial z by ring, abs_sub_comm, abs_of_nonneg h.1]
    exact h.2
  | succ k ih =>
    let a : ℝ := (1-1/(2*((k:ℝ)+1)))*periodY z
    have ha₀ : 0 ≤ 1-1/(2*((k:ℝ)+1)) := by
      have hp : 0 < 2*((k:ℝ)+1) := by positivity
      apply sub_nonneg.mpr
      exact (div_le_one hp).2 (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    have ha : 0 ≤ a := mul_nonneg ha₀ (periodY_pos hz).le
    have ha1 : a ≤ 1 :=
      (mul_le_of_le_one_left (periodY_pos hz).le (sub_le_self _ (by positivity))).trans (periodY_le_one z)
    rw [periodJ_succ, periodJTruncated]
    change |periodX z/((k:ℝ)+1)+a*periodJ k z -
      (periodX z/((k:ℝ)+1)+a*periodJTruncated k z)| ≤ _
    rw [show periodX z/((k:ℝ)+1)+a*periodJ k z -
      (periodX z/((k:ℝ)+1)+a*periodJTruncated k z) = a*(periodJ k z-periodJTruncated k z) by ring,
      abs_mul, abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha1).trans ih

private theorem bracketSum_abs_le (n : ℕ) {z : ℝ} {J : ℕ → ℝ → ℝ} {B : ℝ}
    (hJ : ∀ i : ℕ, |J i z| ≤ B) :
    |∑ i ∈ Finset.range (n+1), periodCoefficient n i*((i:ℝ)+1/2)*J i z| ≤
      periodModeWeight n*B := by
  rw [periodModeWeight, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs (fun i => periodCoefficient n i*((i:ℝ)+1/2)*J i z) _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  simp only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+1/2)]
  exact mul_le_mul_of_nonneg_left (hJ i) (by positivity)

private theorem bracket_abs_bound {z : ℝ} (hz : z ∈ Ioc 0 1) (n : ℕ) {J : ℕ → ℝ → ℝ}
    {B : ℝ} (hJ : ∀ i : ℕ, |J i z| ≤ B) :
    |periodBracketWith J n z| ≤ 2+2*periodModeWeight n*B := by
  unfold periodBracketWith
  have hs := bracketSum_abs_le n hJ
  calc
    _ ≤ |2*(-1:ℝ)^n|+|2*periodX z*(∑ i ∈ Finset.range (n+1),
        periodCoefficient n i*((i:ℝ)+1/2)*J i z)| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (2*(-1:ℝ)^n)
        (-(2*periodX z*(∑ i ∈ Finset.range (n+1), periodCoefficient n i*((i:ℝ)+1/2)*J i z)))
    _ ≤ _ := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_pow,
        abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (periodX_nonneg hz)]
      have hq := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg _) (periodX_le_one hz)).trans hs)
        (show (0:ℝ) ≤ 2 by norm_num)
      linarith

theorem periodBracket_bounds {z : ℝ} (hz : z ∈ Ioc 0 1) (n : ℕ) :
    |periodBracket n z| ≤ periodBracketMajorant n z ∧
    |periodBracketTruncated n z| ≤ periodBracketMajorant n z ∧
    |periodBracket n z-periodBracketTruncated n z| ≤ 2*periodModeWeight n*periodEpsilonLog := by
  have hε : 0 ≤ periodEpsilonLog := by unfold periodEpsilonLog; positivity
  have hJ (i : ℕ) : |periodJ i z| ≤ log 2+periodEpsilonLog+periodL z := by
    obtain ⟨hn,hm,hu⟩ := periodJ_bounds hz i
    rw [abs_of_nonneg hn]
    linarith
  have hJt (i : ℕ) : |periodJTruncated i z| ≤ log 2+periodEpsilonLog+periodL z := by
    calc
      _ = |periodJ i z+(periodJTruncated i z-periodJ i z)| := by congr 1; ring
      _ ≤ |periodJ i z|+|periodJTruncated i z-periodJ i z| := abs_add_le _ _
      _ ≤ _ := by
        obtain ⟨hn,hm,hu⟩ := periodJ_bounds hz i
        rw [abs_of_nonneg hn, abs_sub_comm (periodJTruncated i z)]
        linarith [periodJTruncated_error hz i]
  refine ⟨bracket_abs_bound hz n hJ, bracket_abs_bound hz n hJt, ?_⟩
  have hs := bracketSum_abs_le n (J := fun i z => periodJ i z-periodJTruncated i z)
    (fun i => periodJTruncated_error hz i)
  unfold periodBracket periodBracketTruncated periodBracketWith
  rw [show (2*(-1:ℝ)^n - 2*periodX z*(∑ i ∈ Finset.range (n+1),
      periodCoefficient n i*((i:ℝ)+1/2)*periodJ i z)) -
      (2*(-1:ℝ)^n - 2*periodX z*(∑ i ∈ Finset.range (n+1),
        periodCoefficient n i*((i:ℝ)+1/2)*periodJTruncated i z)) =
      -(2*periodX z)*(∑ i ∈ Finset.range (n+1),
        periodCoefficient n i*((i:ℝ)+1/2)*(periodJ i z-periodJTruncated i z)) by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring, abs_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg (periodX_nonneg hz)]
  have hu := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (abs_nonneg _) (periodX_le_one hz)).trans hs)
    (show (0:ℝ) ≤ 2 by norm_num)
  linarith

private theorem periodRegularFactor_nonneg' (k : ℕ) : 0 ≤ periodRegularFactor k :=
  div_nonneg (regularCoefficient_nonneg k) (by positivity)

theorem periodDPlus_pos : 0 < periodDPlus := by
  have h0 : periodRegularFactor 0 = 1 := by norm_num [periodRegularFactor, regularCoefficient_zero]
  have hs : 1 ≤ ∑ k ∈ Finset.range 31, periodRegularFactor k := by
    rw [← h0]
    exact Finset.single_le_sum (f := periodRegularFactor)
      (fun k _ => periodRegularFactor_nonneg' k) (by decide : 0 ∈ Finset.range 31)
  have he : 0 ≤ periodEpsilonA := mul_nonneg (by norm_num) (periodRegularFactor_nonneg' 31)
  unfold periodDPlus
  linarith

theorem periodLambda_bounds {z : ℝ} (hz : z ∈ Ioc 0 1) :
    1 < 5*log (2:ℝ) ∧ 5*log 2 ≤ periodLambda z := by
  have h₂ := period_log_enclosure
  dsimp only at h₂
  have hL := periodL_nonneg hz
  constructor
  · linarith only [h₂.1,h₂.2.1]
  · unfold periodLambda
    linarith only [hL]

theorem period_factor_bounds {z : ℝ} (hz : z ∈ Ioc 0 1) :
    (0 ≤ periodRegularPartial z ∧ periodRegularPartial z ≤ hypergeometricF (z/2) ∧
      hypergeometricF (z/2) ≤ periodDPlus) ∧
    (0 ≤ periodLogarithmicPartial z ∧ periodLogarithmicPartial z ≤ π*hypergeometricF (1-z/2) ∧
      π*hypergeometricF (1-z/2) ≤ periodDPlus*periodLambda z) ∧
    (0 < sqrt (1-z/2) ∧ sqrt (1-z/2) ≤ periodSqrtPartial z ∧ periodSqrtPartial z ≤ 1) := by
  let DS := ∑ k ∈ Finset.range 31, periodRegularFactor k
  have hAn : 0 ≤ periodRegularPartial z := Finset.sum_nonneg
    fun k _ => mul_nonneg (periodRegularFactor_nonneg' k) (pow_nonneg hz.1.le _)
  have hAs : periodRegularPartial z ≤ DS := by
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_of_le_one_right (periodRegularFactor_nonneg' k) (pow_le_one₀ hz.1.le hz.2)
  have hAt := period_regular_tail hz
  have hA : hypergeometricF (z/2) ≤ periodDPlus := by
    change hypergeometricF (z/2) ≤ DS + 2*periodRegularFactor 31
    linarith only [hAt.2,hAs]
  have hL : 0 ≤ periodL z := periodL_nonneg hz
  have hlog : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hcor (k : ℕ) : 0 ≤ periodLambda z-logarithmicCorrection k := by
    unfold periodLambda
    linarith only [(period_logarithmic_correction_bound k).2,hL,hlog]
  have hBn : 0 ≤ periodLogarithmicPartial z := by
    apply Finset.sum_nonneg
    intro k _
    simp only [one_div,log_inv]
    exact mul_nonneg (mul_nonneg (periodRegularFactor_nonneg' k) (hcor k)) (pow_nonneg hz.1.le _)
  have hBs : periodLogarithmicPartial z ≤ DS * periodLambda z := by
    unfold DS
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    simp only [one_div,log_inv]
    calc
      _ ≤ periodRegularFactor k*(periodLambda z-logarithmicCorrection k) :=
        mul_le_of_le_one_right (mul_nonneg (periodRegularFactor_nonneg' k) (hcor k))
          (pow_le_one₀ hz.1.le hz.2)
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (period_logarithmic_correction_bound k).1)
        (periodRegularFactor_nonneg' k)
  have hBt : 0 ≤ π*hypergeometricF (1-z/2)-periodLogarithmicPartial z ∧
      π*hypergeometricF (1-z/2)-periodLogarithmicPartial z ≤ 2*periodRegularFactor 31*periodLambda z := by
    simpa only [one_div,log_inv,periodLambda,periodL] using period_logarithmic_tail hz
  have hB : π*hypergeometricF (1-z/2) ≤ periodDPlus*periodLambda z := by
    change π*hypergeometricF (1-z/2) ≤ (DS+2*periodRegularFactor 31)*periodLambda z
    rw [add_mul]
    linarith only [hBt.2,hBs]
  exact ⟨⟨hAn,sub_nonneg.mp hAt.1,hA⟩,⟨hBn,sub_nonneg.mp hBt.1,hB⟩,
    ⟨sqrt_pos_of_pos (by linarith [hz.2]),sub_nonneg.mp (period_sqrt_tail hz).1,
      periodSqrtPartial_le_one hz.1.le⟩⟩

end

end PersymmetricExtremals.Chains.SineContinuum
