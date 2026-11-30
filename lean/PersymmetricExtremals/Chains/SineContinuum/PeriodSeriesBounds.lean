import PersymmetricExtremals.Chains.SineContinuum.LogarithmicSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Coefficient estimates for the two period series in Section 6.6. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set MeasureTheory

theorem period_regular_coefficient_decrease (k : ℕ) :
    regularCoefficient (k+1) / (2:ℝ)^(k+1) ≤ regularCoefficient k / (2:ℝ)^k / 2 := by
  rw [regularCoefficient_halved_recurrence]
  have hc : 0 ≤ regularCoefficient k / (2:ℝ)^k := by
    exact div_nonneg (regularCoefficient_nonneg k) (by positivity)
  have hk : (2*(k:ℝ)+1)^2 ≤ (2*((k:ℝ)+1))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  apply (div_le_iff₀ (by positivity : 0 < 8*((k:ℝ)+1)^2)).mpr
  have hm := mul_le_mul_of_nonneg_left hk hc
  linarith

private theorem correction_eq_integral (k : ℕ) :
    logarithmicCorrection k = 4*∫ t in (0:ℝ)..1, (1-t^(2*k))/(1+t) := by
  have hab : (0:ℝ) ≤ 1 := by norm_num
  have hden (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 1+t ≠ 0 := by linarith [ht.1]
  have hc (j : ℕ) : IntervalIntegrable (fun t => (1-t^(2*j))/(1+t)) volume 0 1 :=
    ((by fun_prop : ContinuousOn (fun t : ℝ => 1-t^(2*j)) (Icc 0 1)).div (by fun_prop)
      hden).intervalIntegrable_of_Icc hab
  induction k with
  | zero => simp [logarithmicCorrection_zero]
  | succ k ih =>
    rw [logarithmicCorrection_succ, ih]
    have he : (∫ t in (0:ℝ)..1, (1-t^(2*(k+1)))/(1+t)) =
        ∫ t in (0:ℝ)..1, (1-t^(2*k))/(1+t)+(t^(2*k)-t^(2*k+1)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le hab] using ht
      dsimp only
      rw [show 2*(k+1)=2*k+2 by omega, pow_add t (2*k) 2, pow_succ t (2*k)]
      field_simp [hden t ht']
      ring
    have hI (m : ℕ) : IntervalIntegrable (fun t : ℝ => t^m) volume 0 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [he, intervalIntegral.integral_add (hc k) ((hI (2*k)).sub (hI (2*k+1))),
      intervalIntegral.integral_sub (hI _) (hI _), integral_pow, integral_pow]
    norm_num
    field_simp
    ring

theorem period_logarithmic_correction_bound (k : ℕ) :
    0 ≤ logarithmicCorrection k ∧ logarithmicCorrection k < 4*log 2 := by
  refine ⟨Finset.sum_nonneg (fun i _ => by positivity), ?_⟩
  have hab : (0:ℝ) ≤ 1 := by norm_num
  have hden (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 1+t ≠ 0 := by linarith [ht.1]
  have hlog : (∫ t in (0:ℝ)..1, 1/(1+t)) = log 2 := by
    rw [show (fun t : ℝ => 1/(1+t)) = fun t => (fun y => 1/y) (t+1) by
      funext t; rw [add_comm]]
    rw [intervalIntegral.integral_comp_add_right]
    norm_num [integral_one_div_of_pos]
  have hu (p : ℕ) :
      IntervalIntegrable (fun t => t^p/(1+t)) volume (0:ℝ) 1 :=
    ((continuous_id.pow p).continuousOn.div (by fun_prop) hden).intervalIntegrable_of_Icc hab
  have hm : (∫ t in (0:ℝ)..1, (1/2:ℝ)*t^(2*k)) ≤
      ∫ t in (0:ℝ)..1, t^(2*k)/(1+t) := by
    exact intervalIntegral.integral_mono_on hab
      (((continuous_id.pow (2*k)).const_mul (1/2:ℝ)).intervalIntegrable 0 1) (hu _)
      (fun t ht => (le_div_iff₀ (by linarith [ht.1] : 0 < 1+t)).mpr
        (by nlinarith [mul_nonneg (pow_nonneg ht.1 (2*k)) (sub_nonneg.mpr ht.2)]))
  rw [intervalIntegral.integral_const_mul, integral_pow] at hm
  norm_num at hm
  have hpos : 0 < ∫ t in (0:ℝ)..1, t^(2*k)/(1+t) :=
    (by positivity : 0 < (1/2:ℝ) * (2*(k:ℝ)+1)⁻¹).trans_le hm
  calc
    logarithmicCorrection k = 4*((∫ t in (0:ℝ)..1, 1/(1+t)) -
        ∫ t in (0:ℝ)..1, t^(2*k)/(1+t)) := by
      rw [correction_eq_integral]
      simp_rw [sub_div]
      rw [intervalIntegral.integral_sub]
      · simpa only [pow_zero] using hu 0
      · exact hu _
    _ < 4*log 2 := by rw [hlog]; linarith

end

end PersymmetricExtremals.Chains.SineContinuum
