import PersymmetricExtremals.Chains.SineContinuum.Article
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set
open scoped Interval

noncomputable section

private theorem ellipticIntegrand_pos {p : ℝ} (hp : p ∈ Ico 0 1) (x : ℝ) :
    0 < 1 - p * sin x^2 := by
  have hs : sin x^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq x, sq_nonneg (cos x)]
  have hm := mul_le_of_le_one_right hp.1 hs
  linarith [hp.2]

theorem hypergeometricF_strictMonoOn : StrictMonoOn hypergeometricF (Ico 0 1) := by
  intro p hp q hq hpq
  have hK : Chains.SineJacobi.ellipticK p < Chains.SineJacobi.ellipticK q := by
    unfold Chains.SineJacobi.ellipticK
    have hcont {z : ℝ} (hz : z ∈ Ico 0 1) :
        ContinuousOn (fun x => 1 / sqrt (1 - z * sin x^2)) (Icc (0 : ℝ) (π / 2)) := by
      apply continuousOn_const.div (by fun_prop)
      intro x _
      exact (sqrt_pos.mpr (ellipticIntegrand_pos hz x)).ne'
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by positivity) (hcont hp) (hcont hq) ?_ ?_
    · intro x _
      apply div_le_div_of_nonneg_left zero_le_one (sqrt_pos.mpr (ellipticIntegrand_pos hq x))
      apply sqrt_le_sqrt
      have h := mul_le_mul_of_nonneg_right hpq.le (sq_nonneg (sin x))
      linarith
    · refine ⟨π / 4, ⟨by positivity, by linarith [pi_pos]⟩, ?_⟩
      apply div_lt_div_of_pos_left zero_lt_one (sqrt_pos.mpr (ellipticIntegrand_pos hq _))
      apply sqrt_lt_sqrt (ellipticIntegrand_pos hq _).le
      have hs : 0 < sin (π / 4) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
      have h := mul_lt_mul_of_pos_right hpq (sq_pos_of_pos hs)
      linarith
  rw [ellipticK_parameter_eq_F hp.1 hp.2, ellipticK_parameter_eq_F hq.1 hq.2] at hK
  exact (mul_lt_mul_iff_of_pos_left (by positivity : 0 < π / 2)).mp hK

theorem hypergeometricF_pos {p : ℝ} (hp : p ∈ Ico 0 1) : 0 < hypergeometricF p := by
  have h0 : hypergeometricF 0 = 1 := ordinaryHypergeometric_zero _ _ _
  have h := hypergeometricF_strictMonoOn.monotoneOn
    (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩) hp hp.1
  linarith

/-- The elliptic period ratio as a function of the parameter. -/
def periodRatio (p : ℝ) : ℝ := hypergeometricF (1 - p) / hypergeometricF p

theorem periodRatio_strictAntiOn : StrictAntiOn periodRatio (Ioo (0 : ℝ) 1) := by
  intro p hp q hq hpq
  have hp' : p ∈ Ico 0 1 := Ioo_subset_Ico_self hp
  have hq' : q ∈ Ico 0 1 := Ioo_subset_Ico_self hq
  have hp'' : 1 - p ∈ Ico 0 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hq'' : 1 - q ∈ Ico 0 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  apply (div_lt_div_iff₀ (hypergeometricF_pos hq') (hypergeometricF_pos hp')).mpr
  exact mul_lt_mul (hypergeometricF_strictMonoOn hq'' hp'' (by linarith))
    (hypergeometricF_strictMonoOn hp' hq' hpq).le
    (hypergeometricF_pos hp') (hypergeometricF_pos hp'').le

theorem periodRatio_pos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < periodRatio p :=
  div_pos (hypergeometricF_pos ⟨by linarith [hp.2], by linarith [hp.1]⟩)
    (hypergeometricF_pos (Ioo_subset_Ico_self hp))

/-- Jacobi inversion in the printed direction, starting with any `0 < p < 1`. -/
theorem theta_from_periodRatio {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let v := periodRatio p
    p = thetaTwo v^4 / thetaThree v^4 ∧
    1-p = thetaFour v^4 / thetaThree v^4 ∧
    hypergeometricF p = thetaThree v^2 := by
  let v := periodRatio p
  let y := thetaTwo v^4 / thetaThree v^4
  have hv : 0 < v := periodRatio_pos hp
  obtain ⟨hy, hy', h₄, h₃, hratio⟩ := hypergeometric_theta_inversion hv
  have hmem : y ∈ Ioo 0 1 := ⟨hy, hy'⟩
  have he : periodRatio y = v := by
    unfold periodRatio
    rw [hratio, mul_div_cancel_right₀ _ (hypergeometricF_pos (Ioo_subset_Ico_self hmem)).ne']
  have hp' : p = y := periodRatio_strictAntiOn.injOn hp hmem he.symm
  refine ⟨hp', ?_, ?_⟩
  · change 1 - p = thetaFour v^4 / thetaThree v^4
    rw [hp']
    exact h₄
  · change hypergeometricF p = thetaThree v^2
    rw [hp']
    exact h₃

/-- Theta constants as functions of the real nome in `(0,1)`. -/
def thetaTwoNome (q : ℝ) : ℝ := thetaTwo (-log q / π)

def thetaThreeNome (q : ℝ) : ℝ := thetaThree (-log q / π)

def thetaFourNome (q : ℝ) : ℝ := thetaFour (-log q / π)

theorem thetaThreeNome_quartic {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    thetaThreeNome q^4 = thetaTwoNome q^4 + thetaFourNome q^4 := by
  have h := theta_quartic (v := -log q / π) (div_pos (neg_pos.mpr (log_neg hq.1 hq.2)) pi_pos)
  exact h.trans (add_comm _ _)

theorem thetaNome_duplication {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    thetaThreeNome q * thetaFourNome q = thetaFourNome (q^2)^2 := by
  unfold thetaThreeNome thetaFourNome
  rw [log_pow]
  have h : -(2 * log q) / π = 2 * (-log q / π) := by ring
  rw [Nat.cast_ofNat, h]
  exact thetaThree_mul_thetaFour (div_pos (neg_pos.mpr (log_neg hq.1 hq.2)) pi_pos)

end
end PersymmetricExtremals.Chains.SineContinuum
