import PersymmetricExtremals.Chains.SineContinuum.PeriodSeriesBounds
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The four one-sided power-series remainders of Section 6.6. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set

private theorem geometric_tail_bound {f : ℕ → ℝ} {F : ℝ} (hSum : HasSum f F)
    (N : ℕ) {B : ℝ} (hNonneg : ∀ j, 0 ≤ f (j+N))
    (hB : ∀ j, f (j+N) ≤ B*(1/2:ℝ)^j) :
    0 ≤ F - ∑ j ∈ Finset.range N, f j ∧ F - ∑ j ∈ Finset.range N, f j ≤ 2*B := by
  have hdecomp := hSum.summable.sum_add_tsum_nat_add N
  rw [hSum.tsum_eq] at hdecomp
  have htail : F-(∑ j ∈ Finset.range N, f j) = ∑' j, f (j+N) := by linarith
  rw [htail]
  have hG : Summable (fun j : ℕ => B*(1/2:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left B
  have hU := ((summable_nat_add_iff N).mpr hSum.summable).tsum_le_tsum hB hG
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)] at hU
  exact ⟨tsum_nonneg hNonneg, by linarith⟩

/-- Coefficients of the regular elliptic series in the variable `z=2p`. -/
def periodRegularFactor (k : ℕ) : ℝ := regularCoefficient k/(2:ℝ)^k

private theorem periodRegularFactor_nonneg (k : ℕ) : 0 ≤ periodRegularFactor k :=
  div_nonneg (regularCoefficient_nonneg k) (by positivity)

private theorem periodRegularFactor_geometric (N j : ℕ) :
    periodRegularFactor (j+N) ≤ periodRegularFactor N*(1/2:ℝ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := period_regular_coefficient_decrease (j+N)
    change periodRegularFactor (j+N+1) ≤ periodRegularFactor (j+N)/2 at h
    rw [show j.succ+N=j+N+1 by omega]
    apply h.trans
    rw [pow_succ]
    linarith

def periodRegularPartial (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 31, periodRegularFactor k*z^k

def periodLogarithmicPartial (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 31, periodRegularFactor k*(5*log 2+log (1/z)-logarithmicCorrection k)*z^k

theorem period_regular_tail {z : ℝ} (hz : z ∈ Ioc 0 1) :
    0 ≤ hypergeometricF (z/2)-periodRegularPartial z ∧
    hypergeometricF (z/2)-periodRegularPartial z ≤ 2*periodRegularFactor 31 := by
  let f (j : ℕ) := periodRegularFactor j*z^j
  have hB (N j : ℕ) : f (j+N) ≤ periodRegularFactor N*(1/2:ℝ)^j := by
    exact (mul_le_of_le_one_right (periodRegularFactor_nonneg _) (pow_le_one₀ hz.1.le hz.2)).trans
      (periodRegularFactor_geometric N j)
  have hfn (j : ℕ) : 0 ≤ f j := mul_nonneg (periodRegularFactor_nonneg _) (pow_nonneg hz.1.le _)
  have hs : Summable f := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left (periodRegularFactor 0))
    (fun j => by simpa only [Real.norm_of_nonneg (hfn j), Nat.add_zero] using hB 0 j)
  have he : HasSum f (hypergeometricF (z/2)) := by
    have h := hs.hasSum
    rw [hypergeometricF_regular_series]
    convert h using 1
    apply tsum_congr
    intro j
    unfold f periodRegularFactor
    rw [div_pow]
    ring
  exact geometric_tail_bound he 31 (fun j => hfn (j+31)) (hB 31)

theorem period_logarithmic_tail {z : ℝ} (hz : z ∈ Ioc 0 1) :
    0 ≤ π*hypergeometricF (1-z/2)-periodLogarithmicPartial z ∧
    π*hypergeometricF (1-z/2)-periodLogarithmicPartial z ≤
      2*periodRegularFactor 31*(5*log 2+log (1/z)) := by
  let C := 5*log 2+log (1/z)
  let f (j : ℕ) := periodRegularFactor j*(C-logarithmicCorrection j)*z^j
  have hlog : 0 ≤ log (1/z) := log_nonneg ((one_le_div hz.1).mpr hz.2)
  have h2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; linarith
  have hPos (j : ℕ) : 0 ≤ C-logarithmicCorrection j := by
    unfold C
    linarith [(period_logarithmic_correction_bound j).2]
  have hNonneg (j : ℕ) : 0 ≤ f j :=
    mul_nonneg (mul_nonneg (periodRegularFactor_nonneg _) (hPos _)) (pow_nonneg hz.1.le _)
  have hSum : HasSum f (π*hypergeometricF (1-z/2)) := hypergeometricF_logarithmic_halved hz
  have hu (j : ℕ) : f (j+31) ≤ (periodRegularFactor 31*C)*(1/2:ℝ)^j := by
    calc
      f (j+31) ≤ periodRegularFactor (j+31)*(C-logarithmicCorrection (j+31)) :=
        mul_le_of_le_one_right (mul_nonneg (periodRegularFactor_nonneg _) (hPos _))
          (pow_le_one₀ hz.1.le hz.2)
      _ ≤ periodRegularFactor (j+31)*C :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (period_logarithmic_correction_bound _).1)
          (periodRegularFactor_nonneg _)
      _ ≤ (periodRegularFactor 31*(1/2:ℝ)^j)*C :=
        mul_le_mul_of_nonneg_right (periodRegularFactor_geometric 31 j) hC
      _ = _ := by ring
  obtain ⟨hL,hU⟩ := geometric_tail_bound hSum 31 (fun j => hNonneg (j+31)) hu
  exact ⟨hL, hU.trans_eq (by ring)⟩

private def sqrtPeriodCoeff (n : ℕ) : ℝ := Ring.choose (1/2:ℝ) n*(-1:ℝ)^n

private theorem sqrtPeriodCoeff_step (n : ℕ) :
    ((n:ℝ)+1)*sqrtPeriodCoeff (n+1) = ((n:ℝ)-1/2)*sqrtPeriodCoeff n := by
  have h := Ring.choose_smul_choose (1/2:ℝ) (n:=n+1) (k:=n) (Nat.le_succ n)
  rw [Nat.choose_succ_self_right, show n+1-n=1 by omega, Ring.choose_one_right, nsmul_eq_mul] at h
  push_cast at h
  unfold sqrtPeriodCoeff
  rw [pow_succ]
  linear_combination -(-1:ℝ)^n*h

private theorem sqrtPeriodCoeff_neg_index (n : ℕ) : sqrtPeriodCoeff (n+1) ≤ 0 := by
  induction n with
  | zero => norm_num [sqrtPeriodCoeff, Ring.choose_one_right]
  | succ n ih =>
    have hn : 0 < (n.succ:ℝ)+1 := by positivity
    have hcoeff : 0 ≤ (n.succ:ℝ)-1/2 := by
      rw [Nat.cast_succ]
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hmul : ((n.succ:ℝ)+1)*sqrtPeriodCoeff (n.succ+1) ≤ 0 := by
      rw [sqrtPeriodCoeff_step]
      exact mul_nonpos_of_nonneg_of_nonpos hcoeff ih
    by_contra! h
    exact (mul_pos hn h).not_ge hmul

private theorem sqrtPeriodCoeff_antitone : Antitone (fun n : ℕ => -sqrtPeriodCoeff (n+1)) := by
  apply antitone_nat_of_succ_le
  intro n
  apply neg_le_neg
  have hN : 0 < (n.succ:ℝ)+1 := by positivity
  apply (mul_le_mul_iff_of_pos_left hN).1
  rw [sqrtPeriodCoeff_step]
  exact mul_le_mul_of_nonpos_right (by linarith) (sqrtPeriodCoeff_neg_index n)

private theorem sqrtPeriod_hasSum {z : ℝ} (hz : z ∈ Ioc 0 1) :
    HasSum (fun n => sqrtPeriodCoeff n*(z/2)^n) (sqrt (1-z/2)) := by
  have hBall : -(z/2) ∈ Metric.eball (0:ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist]
    simp only [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hz.1)]
    exact (ENNReal.ofReal_lt_one).2 (by linarith [hz.2])
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:=1/2)).hasSum hBall
  rw [Real.sqrt_eq_rpow]
  convert h using 1
  · funext j
    rw [show -(z/2) = (-1:ℝ)*(z/2) by ring]
    simp only [binomialSeries_apply, List.prod_ofFn, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, sqrtPeriodCoeff, mul_pow]
    ring
  · congr 1
    ring

def periodSqrtPartial (z : ℝ) : ℝ :=
  ∑ n ∈ Finset.range 31, sqrtPeriodCoeff n*(z/2)^n

theorem periodSqrtPartial_le_one {z : ℝ} (hz : 0 ≤ z) :
    periodSqrtPartial z ≤ 1 := by
  unfold periodSqrtPartial
  rw [show (31:ℕ)=30+1 by decide, Finset.sum_range_succ']
  have h : (∑ j ∈ Finset.range 30, sqrtPeriodCoeff (j+1)*(z/2)^(j+1)) ≤ 0 :=
    Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (sqrtPeriodCoeff_neg_index j)
      (pow_nonneg (div_nonneg hz (by norm_num)) _))
  simp [sqrtPeriodCoeff] at h ⊢
  linarith

theorem period_sqrt_tail {z : ℝ} (hz : z ∈ Ioc 0 1) :
    0 ≤ periodSqrtPartial z-sqrt (1-z/2) ∧
    periodSqrtPartial z-sqrt (1-z/2) ≤ |Ring.choose (1/2:ℝ) 31|/(2:ℝ)^30 := by
  have hp : 0 ≤ z/2 := by linarith [hz.1]
  have hq : z/2 ≤ (1/2:ℝ) := by linarith [hz.2]
  have hneg (j : ℕ) : 0 ≤ -(sqrtPeriodCoeff (j+31)*(z/2)^(j+31)) :=
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by
      simpa [Nat.add_assoc] using sqrtPeriodCoeff_neg_index (j+30)) (pow_nonneg hp _))
  have hAbs : -sqrtPeriodCoeff 31 = |Ring.choose (1/2:ℝ) 31| := by
    rw [← abs_of_nonpos (sqrtPeriodCoeff_neg_index 30), sqrtPeriodCoeff,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  have hu (j : ℕ) :
      -(sqrtPeriodCoeff (j+31)*(z/2)^(j+31)) ≤
        ((-sqrtPeriodCoeff 31)/(2:ℝ)^31)*(1/2:ℝ)^j := by
    have hC := sqrtPeriodCoeff_antitone (show 30 ≤ j+30 by omega)
    change -sqrtPeriodCoeff (j+30+1) ≤ -sqrtPeriodCoeff 31 at hC
    rw [show j+30+1=j+31 by omega] at hC
    rw [← neg_mul]
    calc
      _ ≤ (-sqrtPeriodCoeff 31)*(z/2)^(j+31) :=
        mul_le_mul_of_nonneg_right hC (pow_nonneg hp _)
      _ ≤ (-sqrtPeriodCoeff 31)*(1/2:ℝ)^(j+31) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hq _) (neg_nonneg.mpr (sqrtPeriodCoeff_neg_index 30))
      _ = _ := by rw [pow_add, div_pow]; ring
  obtain ⟨hL,hU⟩ := geometric_tail_bound (sqrtPeriod_hasSum hz).neg 31 hneg hu
  simp only [Finset.sum_neg_distrib, sub_neg_eq_add] at hL hU
  rw [hAbs, show (31:ℕ)=30+1 by decide, pow_succ] at hU
  exact ⟨by unfold periodSqrtPartial; linarith, by
    unfold periodSqrtPartial
    linarith⟩

def periodLogPartial (z : ℝ) : ℝ :=
  -(∑ j ∈ Finset.range 30, (z/2)^(j+1)/((j:ℝ)+1))

theorem period_log_tail {z : ℝ} (hz : z ∈ Ioc 0 1) :
    0 ≤ periodLogPartial z-log (1-z/2) ∧
    periodLogPartial z-log (1-z/2) ≤ 1/((2:ℝ)^30*31) := by
  have hp : 0 ≤ z/2 := by linarith [hz.1]
  have hq : z/2 ≤ (1/2:ℝ) := by linarith [hz.2]
  have hs := hasSum_pow_div_log_of_abs_lt_one (x:=z/2) (by rw [abs_of_nonneg hp]; linarith)
  let f (j : ℕ) := (z/2)^(j+1)/((j:ℝ)+1)
  have hu (j : ℕ) : f (j+30) ≤ (1/((2:ℝ)^31*31))*(1/2:ℝ)^j := by
    have hr : (31:ℝ) ≤ ((j+30:ℕ):ℝ)+1 := by
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    have h31 : 0 < (31:ℝ) := by norm_num
    calc
      _ ≤ (z/2)^(j+30+1)/31 :=
        div_le_div_of_nonneg_left (pow_nonneg hp _) h31 hr
      _ ≤ (1/2:ℝ)^(j+30+1)/31 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hp hq _) h31.le
      _ = _ := by
        rw [show j+30+1=j+31 by omega, pow_add, div_pow]
        ring
  obtain ⟨hL,hU⟩ := geometric_tail_bound (show HasSum f (-log (1-z/2)) from hs) 30
    (fun j => div_nonneg (pow_nonneg hp _) (by positivity)) hu
  unfold periodLogPartial
  rw [show (31:ℕ)=30+1 by decide, pow_succ] at hU
  exact ⟨by dsimp [f] at hL; linarith, by dsimp [f] at hU; linarith⟩

end

end PersymmetricExtremals.Chains.SineContinuum
