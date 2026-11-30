import PersymmetricExtremals.Chains.SineContinuum.FrobeniusCoefficients
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Data.Nat.Choose.Central

namespace PersymmetricExtremals.Chains.SineContinuum

open Real
noncomputable section

/-- The central binomial coefficient normalized by the binomial sum. -/
def normalizedCentralBinom (k : ℕ) : ℝ := (k.centralBinom : ℝ) / (4:ℝ)^k

private theorem normalizedCentralBinom_nonneg (k : ℕ) : 0 ≤ normalizedCentralBinom k :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

private theorem normalizedCentralBinom_succ (k : ℕ) :
    (k+1:ℝ) * normalizedCentralBinom (k+1) =
      (k+1/2:ℝ) * normalizedCentralBinom k := by
  have h := congrArg (fun t : ℕ => (t:ℝ)) (Nat.succ_mul_centralBinom_succ k)
  push_cast at h
  unfold normalizedCentralBinom
  rw [pow_succ]
  field_simp
  nlinarith only [h]

theorem regularCoefficient_eq_normalizedCentralBinom (k : ℕ) :
    regularCoefficient k = normalizedCentralBinom k ^ 2 := by
  induction k with
  | zero => simp [regularCoefficient_zero, normalizedCentralBinom]
  | succ k ih =>
    have hk : (k+1:ℝ) ≠ 0 := by positivity
    apply mul_right_cancel₀ (pow_ne_zero 2 hk)
    rw [regularCoefficient_succ, ih]
    have h := congrArg (fun t : ℝ => t^2) (normalizedCentralBinom_succ k)
    simp only [mul_pow] at h
    simpa only [mul_comm] using h.symm

private theorem regularCoefficient_lower_mul (j : ℕ) :
    1 ≤ 4*((j+1:ℕ):ℝ)*regularCoefficient (j+1) := by
  induction j with
  | zero =>
    have h := regularCoefficient_succ 0
    norm_num [regularCoefficient_zero] at h ⊢
    linarith
  | succ j ih =>
    let k := j+1
    have hk : 0 < (k:ℝ)+1 := by positivity
    change 1 ≤ 4*((k+1:ℕ):ℝ)*regularCoefficient (k+1)
    rw [Nat.cast_succ]
    apply (mul_le_mul_iff_of_pos_right hk).mp
    change 1 ≤ 4*(k:ℝ)*regularCoefficient k at ih
    have hp : (k:ℝ)*((k:ℝ)+1) ≤ ((k:ℝ)+1/2)^2 := by nlinarith
    have h₁ := mul_le_mul_of_nonneg_right ih hk.le
    have h₂ := mul_le_mul_of_nonneg_right hp (regularCoefficient_nonneg k)
    nlinarith only [h₁, h₂, regularCoefficient_succ k]

/-- The Wallis product gives the upper endpoint with its factor of π. -/
private theorem regularCoefficient_mul_wallis (k : ℕ) :
    Real.Wallis.W k * (2*(k:ℝ)+1) * regularCoefficient k = 1 := by
  induction k with
  | zero => simp [Real.Wallis.W, regularCoefficient_zero]
  | succ k ih =>
    have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
    have hrec := (eq_div_iff (pow_ne_zero 2 hk.ne')).mpr (regularCoefficient_succ k)
    rw [Real.Wallis.W_succ, hrec, Nat.cast_succ]
    calc
      _ = Real.Wallis.W k * (2*(k:ℝ)+1) * regularCoefficient k := by
        field_simp
        ring
      _ = 1 := ih

theorem regularCoefficient_binomial_bounds {k : ℕ} (hk : 0 < k) :
    1/(4*(k:ℝ)) ≤ regularCoefficient k ∧ regularCoefficient k ≤ 1/(π*(k:ℝ)) := by
  have hkR : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  constructor
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < 4*(k:ℝ))).mpr
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simpa only [mul_comm] using regularCoefficient_lower_mul j
  · let t : ℝ := k
    let f := regularCoefficient k
    have hf : 0 ≤ f := regularCoefficient_nonneg k
    have hW := mul_le_mul_of_nonneg_right (Real.Wallis.le_W k)
      (show 0 ≤ (2*t+1)*f by positivity)
    have hw : Real.Wallis.W k * ((2*t+1)*f) = 1 := by
      rw [← mul_assoc]
      exact regularCoefficient_mul_wallis k
    rw [hw] at hW
    have hden : 0 < 2*t+2 := by positivity
    have h₁ : (π/2)*(2*t+1)^2*f ≤ 2*t+2 := by
      have hdiv : ((π/2)*(2*t+1)^2*f)/(2*t+2) ≤ 1 := by
        calc
          _ = (2*t+1)/(2*t+2)*(π/2)*((2*t+1)*f) := by ring
          _ ≤ 1 := hW
      simpa only [one_mul] using (div_le_iff₀ hden).mp hdiv
    have h₂ := mul_le_mul_of_nonneg_right
      (show 4*t*(t+1) ≤ (2*t+1)^2 by nlinarith) (mul_nonneg pi_pos.le hf)
    apply (le_div_iff₀ (by positivity : (0:ℝ) < π*(k:ℝ))).mpr
    change f*(π*t) ≤ 1
    apply (mul_le_mul_iff_of_pos_right (show (0:ℝ) < 4*(t+1) by positivity)).mp
    nlinarith only [h₁, h₂]

theorem normalizedCentralBinom_bounds {k : ℕ} (hk : 0 < k) :
    1/(2*sqrt (k:ℝ)) ≤ normalizedCentralBinom k ∧
      normalizedCentralBinom k ≤ 1/sqrt (π*(k:ℝ)) := by
  have hkR : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨hlo,hup⟩ := regularCoefficient_binomial_bounds hk
  rw [regularCoefficient_eq_normalizedCentralBinom] at hlo hup
  constructor
  · apply le_of_sq_le_sq _ (normalizedCentralBinom_nonneg _)
    have he : (2*sqrt (k:ℝ))^2 = 4*(k:ℝ) := by
      rw [mul_pow, sq_sqrt hkR.le]
      norm_num
    rw [div_pow, one_pow, he]
    exact hlo
  · apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, one_pow, sq_sqrt (mul_nonneg pi_pos.le hkR.le)]
    exact hup

end
end PersymmetricExtremals.Chains.SineContinuum
