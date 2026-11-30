import PersymmetricExtremals.Chains.SineContinuum.NomeInversion
import PersymmetricExtremals.Chains.SineContinuum.FrobeniusSolutions

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set Filter
open scoped Topology

private theorem F_firstDerivative_at_half :
    regularSolution.firstDerivative (1 / 2) =
      (2 / π) * (Operators.SineJacobi.ellipticK₁ (sqrt (1 / 2)) *
        (1 / (2 * sqrt (1 / 2)))) := by
  have hk : |sqrt (1 / 2 : ℝ)| < 1 := by
    rw [abs_of_nonneg (sqrt_nonneg _)]
    exact (sqrt_lt' zero_lt_one).2 (by norm_num)
  have h := (((Operators.SineJacobi.ellipticK_deriv hk).comp (1 / 2)
    (hasDerivAt_sqrt (by norm_num : (1 / 2 : ℝ) ≠ 0))).const_mul (2 / π))
  have hF : hypergeometricF =ᶠ[𝓝 (1 / 2 : ℝ)]
      (fun x => (2 / π) * Operators.SineJacobi.ellipticK (sqrt x)) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    rw [← Chains.SineJacobi.ellipticK_square, sq_sqrt hx.1.le,
      ellipticK_parameter_eq_F hx.1.le hx.2]
    field_simp [pi_ne_zero]
  exact ((regularSolution.hasDerivAt_value (1 / 2) (by norm_num [mem_Ioo])).deriv.symm).trans
    (h.congr_of_eventuallyEq hF).deriv

/-- The complementary Wronskian in §8a, in the solver normalization with a factor of π
in the reflected solution. -/
theorem periodRatio_weightedWronskian {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    weightedWronskian regularSolution reflectedSolution p = -1 := by
  let k := sqrt (1 / 2 : ℝ)
  have hkpos : 0 < k := sqrt_pos.mpr (by norm_num)
  have hk₂ : k ^ 2 = 1 / 2 := sq_sqrt (by norm_num)
  have hke : k = sqrt 2 / 2 := by
    apply (sq_eq_sq₀ hkpos.le (by positivity)).mp
    rw [hk₂]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num [mem_Ioo]
  have hw := wronskian_eq_two hhalf
  change l₁ (1 / 2) * r (1 / 2) - l (1 / 2) * r₁ (1 / 2) = 2 at hw
  rw [r, r₁, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, l_midpoint, l₁_midpoint,
    ← hke] at hw
  have hK : Operators.SineJacobi.ellipticK k * Operators.SineJacobi.ellipticK₁ k * k =
      π / 2 := by
    field_simp [pi_ne_zero] at hw
    nlinarith [hw]
  have hK' : Operators.SineJacobi.ellipticK k * Operators.SineJacobi.ellipticK₁ k = π * k := by
    apply mul_right_cancel₀ hkpos.ne'
    rw [hK, mul_assoc, ← pow_two, hk₂]
    ring
  have hF : regularSolution.value (1 / 2) =
      (2 / π) * Operators.SineJacobi.ellipticK k := by
    change hypergeometricF (1 / 2) = _
    rw [← Chains.SineJacobi.ellipticK_square, hk₂,
      ellipticK_parameter_eq_F (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    field_simp [pi_ne_zero]
  obtain ⟨c, hc⟩ := weightedWronskian_constant regularSolution reflectedSolution
  rw [hc p hp, ← hc (1 / 2) hhalf]
  unfold weightedWronskian
  simp only [reflectedSolution, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
  change (1 / 2) * (1 / 2) *
    (regularSolution.value (1 / 2) * (-π * regularSolution.firstDerivative (1 / 2)) -
      π * regularSolution.value (1 / 2) * regularSolution.firstDerivative (1 / 2)) = -1
  rw [hF, F_firstDerivative_at_half]
  change (1 / 2) * (1 / 2) *
    ((2 / π) * Operators.SineJacobi.ellipticK k *
      (-π * ((2 / π) * (Operators.SineJacobi.ellipticK₁ k * (1 / (2 * k))))) -
      π * ((2 / π) * Operators.SineJacobi.ellipticK k) *
        ((2 / π) * (Operators.SineJacobi.ellipticK₁ k * (1 / (2 * k))))) = -1
  field_simp [pi_ne_zero, hkpos.ne']
  nlinarith [hK']

/-- The exact Jacobian of the period ratio in §8a. -/
theorem periodRatio_hasDerivAt {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt periodRatio (-1 / (π * p * (1 - p) * hypergeometricF p^2)) p := by
  have hF : 0 < hypergeometricF p := hypergeometricF_pos (Ioo_subset_Ico_self hp)
  have htop := ((reflectedSolution.hasDerivAt_value p hp).div_const π)
  have h := htop.div (regularSolution.hasDerivAt_value p hp) hF.ne'
  have hfun : (fun x => reflectedSolution.value x / π / regularSolution.value x) =
      periodRatio := by
    funext x
    unfold periodRatio
    change π * hypergeometricF (1 - x) / π / hypergeometricF x = _
    rw [mul_div_cancel_left₀ _ pi_ne_zero]
  change HasDerivAt (fun x => reflectedSolution.value x / π / regularSolution.value x) _ p at h
  rw [hfun] at h
  convert h using 1
  have hW := periodRatio_weightedWronskian hp
  change p * (1 - p) * (hypergeometricF p * reflectedSolution.firstDerivative p -
    reflectedSolution.value p * regularSolution.firstDerivative p) = -1 at hW
  change -1 / (π * p * (1 - p) * hypergeometricF p ^ 2) =
    (reflectedSolution.firstDerivative p / π * hypergeometricF p -
       reflectedSolution.value p / π * regularSolution.firstDerivative p) /
       (hypergeometricF p)^2
  field_simp [pi_ne_zero, hp.1.ne', (sub_pos.mpr hp.2).ne', hF.ne']
  linear_combination -hW

theorem periodRatio_image : periodRatio '' Ioo (0 : ℝ) 1 = Ioi 0 := by
  apply Subset.antisymm
  · rintro v ⟨p, hp, rfl⟩
    exact periodRatio_pos hp
  · intro v hv
    obtain ⟨hp, hp', _, _, h⟩ := hypergeometric_theta_inversion (mem_Ioi.mp hv)
    refine ⟨thetaTwo v^4 / thetaThree v^4, ⟨hp, hp'⟩, ?_⟩
    unfold periodRatio
    rw [h, mul_div_cancel_right₀ _ (hypergeometricF_pos ⟨hp.le, hp'⟩).ne']

theorem periodRatio_tendsto_zero_endpoint : Tendsto periodRatio (𝓝[>] (0 : ℝ)) atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨p, hp, hpr⟩ := periodRatio_image.symm ▸
    (show max 1 M ∈ Ioi (0 : ℝ) from zero_lt_one.trans_le (le_max_left 1 M))
  filter_upwards [Ioo_mem_nhdsGT hp.1] with x hx
  calc
    M ≤ max 1 M := le_max_right 1 M
    _ = periodRatio p := hpr.symm
    _ ≤ periodRatio x := (periodRatio_strictAntiOn ⟨hx.1, hx.2.trans hp.2⟩ hp hx.2).le

theorem periodRatio_tendsto_one_endpoint :
    Tendsto periodRatio (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
    exact ha.trans (periodRatio_pos hx)
  · intro b hb
    obtain ⟨p, hp, hpr⟩ := periodRatio_image.symm ▸
      (show b ∈ Ioi (0 : ℝ) from hb)
    filter_upwards [Ioo_mem_nhdsLT hp.2] with x hx
    exact (periodRatio_strictAntiOn hp ⟨hp.1.trans hx.1, hx.2⟩ hx.1).trans_eq hpr

end

end PersymmetricExtremals.Chains.SineContinuum
