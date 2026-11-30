import PersymmetricExtremals.Chains.SineContinuum.AxisEuler
import PersymmetricExtremals.Chains.SineContinuum.AxisKernel
import PersymmetricExtremals.Chains.SineContinuum.ThetaPeriods

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Filter Set
open scoped Topology

/-- Logarithmic nome coordinate in §6.3. -/
def axisEll (u : ℝ) : ℝ := π * periodRatio (axisLambda u)

/-- Complementary period ratio in §6.3. -/
def axisPeriod (u : ℝ) : ℝ := periodRatio (1 - axisLambda u)

def axisNome (u : ℝ) : ℝ := exp (-axisEll u)

def axisComplementNome (u : ℝ) : ℝ := exp (-π * axisPeriod u)

def nomeTau (q : ℝ) : ℝ := sigma₁ q ^ 2 * thetaThreeNome q ^ 2

def nomePi (q : ℝ) : ℝ := thetaThreeNome q * thetaFourNome q

private theorem axisAmplitude_sq {u : ℝ} (hu : 0 < u) :
    axisAmplitude u ^ 2 = 2 * sqrt (axisLambda u) := by
  unfold axisAmplitude
  rw [mul_pow, sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)),
    ← rpow_mul_natCast (axisLambda_mem hu).1.le (1 / 4 : ℝ) 2, sqrt_eq_rpow]
  norm_num

theorem axisA_formulas {u : ℝ} (hu : 0 < u) :
    axisAOne u = 2 * sqrt (axisLambda u) * hypergeometricF (axisLambda u)^2 ∧
    axisATwo u = 2 * sqrt (axisLambda u) * hypergeometricF (1 - axisLambda u)^2 := by
  constructor
  · change (axisAmplitude u * hypergeometricF (axisLambda u))^2 = _
    rw [mul_pow, axisAmplitude_sq hu]
  · change (axisAmplitude u * hypergeometricF (1 - axisLambda u))^2 = _
    rw [mul_pow, axisAmplitude_sq hu]

theorem axisA_pos {u : ℝ} (hu : 0 < u) : 0 < axisAOne u ∧ 0 < axisATwo u := by
  have hp := axisLambda_mem hu
  have hf := hypergeometricF_pos (Ioo_subset_Ico_self hp)
  have hc := hypergeometricF_pos (Ioo_subset_Ico_self (reflect_mem hp))
  have hS := sqrt_pos.mpr hp.1
  obtain ⟨ha, hb⟩ := axisA_formulas hu
  rw [ha, hb]
  exact ⟨by positivity, by positivity⟩

theorem axisEll_pos {u : ℝ} (hu : 0 < u) : 0 < axisEll u :=
  mul_pos pi_pos (periodRatio_pos (axisLambda_mem hu))

theorem axisPeriod_pos {u : ℝ} (hu : 0 < u) : 0 < axisPeriod u :=
  periodRatio_pos (reflect_mem (axisLambda_mem hu))

theorem axisNome_period_relations {u : ℝ} (hu : 0 < u) :
    axisPeriod u = π / axisEll u ∧
    axisPsiTwo u / axisPsiOne u = axisEll u / π ∧
    axisPsiTwo u / axisPsiOne u = (axisPeriod u)⁻¹ ∧
    axisATwo u = axisAOne u * axisEll u ^ 2 / π ^ 2 ∧
    axisAOne u = axisATwo u * axisPeriod u ^ 2 := by
  have hp := axisLambda_mem hu
  have hf := (hypergeometricF_pos (Ioo_subset_Ico_self hp)).ne'
  have hc := (hypergeometricF_pos (Ioo_subset_Ico_self (reflect_mem hp))).ne'
  have ham : axisAmplitude u ≠ 0 := by
    unfold axisAmplitude
    exact (mul_pos (by positivity) (rpow_pos_of_pos hp.1 _)).ne'
  have hComplement : (1 : ℝ) - (1 - axisLambda u) = axisLambda u := by ring
  have hPsi : axisPsiTwo u / axisPsiOne u =
      hypergeometricF (1 - axisLambda u) / hypergeometricF (axisLambda u) := by
    change (axisAmplitude u * hypergeometricF (1 - axisLambda u)) /
      (axisAmplitude u * hypergeometricF (axisLambda u)) = _
    field_simp [ham, hf]
  obtain ⟨h1, h2⟩ := axisA_formulas hu
  rw [hPsi]
  simp only [axisEll, axisPeriod, periodRatio, hComplement]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [pi_ne_zero, hf, hc]
  · field_simp [pi_ne_zero, hf]
  · field_simp [hf, hc]
  · rw [h1, h2]
    field_simp [pi_ne_zero, hf]
  · rw [h1, h2]
    field_simp [hc]

theorem axisEll_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt axisEll (-2 / axisAOne u) u := by
  have hp := axisLambda_mem hu
  obtain ⟨h1, _⟩ := axisA_formulas hu
  have hs := (axisLambda_hyperbolic hu).2.1
  have hF := hypergeometricF_pos (Ioo_subset_Ico_self hp)
  have hS := sqrt_pos.mpr hp.1
  have h := (((periodRatio_hasDerivAt hp).comp u (axisLambda_hasDerivAt hu)).const_mul π)
  change HasDerivAt axisEll _ u at h
  apply h.congr_deriv
  rw [h1, hs]
  field_simp [pi_ne_zero, hp.1.ne', (sub_pos.mpr hp.2).ne', hS.ne', hF.ne']

theorem axisPeriod_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt axisPeriod (2 / (π * axisATwo u)) u := by
  have hp := axisLambda_mem hu
  obtain ⟨_, h2⟩ := axisA_formulas hu
  have hs := (axisLambda_hyperbolic hu).2.1
  have hF := hypergeometricF_pos (Ioo_subset_Ico_self (reflect_mem hp))
  have hS := sqrt_pos.mpr hp.1
  have h := (periodRatio_hasDerivAt (reflect_mem hp)).comp u
    ((hasDerivAt_const u (1 : ℝ)).sub (axisLambda_hasDerivAt hu))
  change HasDerivAt axisPeriod _ u at h
  apply h.congr_deriv
  rw [h2, hs, show (1 : ℝ) - (1 - axisLambda u) = axisLambda u by ring]
  field_simp [pi_ne_zero, hp.1.ne', (sub_pos.mpr hp.2).ne', hS.ne', hF.ne']
  ring

private theorem thetaSquares_from_ratio {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let r := periodRatio p
    thetaTwo r ^ 2 = sqrt p * thetaThree r ^ 2 ∧
    thetaFour r ^ 2 = sqrt (1 - p) * thetaThree r ^ 2 ∧
    hypergeometricF p = thetaThree r ^ 2 := by
  let r := periodRatio p
  have hr : 0 < r := periodRatio_pos hp
  obtain ⟨h2, h4, h3⟩ := theta_from_periodRatio hp
  have hroot (x b : ℝ) (hx : x = b ^ 4 / thetaThree r ^ 4) :
      b ^ 2 = sqrt x * thetaThree r ^ 2 := by
    have h := congrArg sqrt hx
    rw [sqrt_div (by positivity : 0 ≤ b ^ 4),
      show b^4 = (b^2)^2 by ring, show thetaThree r^4 = (thetaThree r^2)^2 by ring,
      sqrt_sq (sq_nonneg b), sqrt_sq (sq_nonneg (thetaThree r))] at h
    exact ((eq_div_iff (pow_ne_zero 2 (gaussianTheta_positive 0 hr).ne')).mp h).symm
  exact ⟨hroot _ _ h2, hroot _ _ h4, h3⟩

theorem axis_nome_arguments (u : ℝ) :
    -log (axisNome u) / π = periodRatio (axisLambda u) ∧
    -log (axisComplementNome u) / π = axisPeriod u := by
  simp only [axisNome, axisComplementNome, axisEll, log_exp, neg_neg, neg_mul]
  constructor <;> field_simp [pi_ne_zero]

theorem axis_nome_inversions {u : ℝ} (hu : 0 < u) :
    let p := axisLambda u
    let q := axisNome u
    let r := axisComplementNome u
    sqrt p = thetaTwoNome q^2 / thetaThreeNome q^2 ∧
    sqrt (1-p) = thetaFourNome q^2 / thetaThreeNome q^2 ∧
    hypergeometricF p = thetaThreeNome q^2 ∧
    thetaThreeNome q^4 = thetaTwoNome q^4 + thetaFourNome q^4 ∧
    sqrt (1-p) = thetaTwoNome r^2 / thetaThreeNome r^2 ∧
    sqrt p = thetaFourNome r^2 / thetaThreeNome r^2 ∧
    hypergeometricF (1-p) = thetaThreeNome r^2 ∧
    thetaThreeNome r^4 = thetaTwoNome r^4 + thetaFourNome r^4 := by
  have hp := axisLambda_mem hu
  have hpc := reflect_mem hp
  obtain ⟨h2, h4, h3⟩ := thetaSquares_from_ratio hp
  obtain ⟨hc2, hc4, hc3⟩ := thetaSquares_from_ratio hpc
  have hn := (gaussianTheta_positive 0 (periodRatio_pos hp)).ne'
  have hcn := (gaussianTheta_positive 0 (periodRatio_pos hpc)).ne'
  obtain ⟨hq, hr⟩ := axis_nome_arguments u
  simp only [thetaTwoNome, thetaThreeNome, thetaFourNome, hq, hr]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    thetaThree (periodRatio (1 - axisLambda u)) ^ 4 =
      thetaTwo (periodRatio (1 - axisLambda u)) ^ 4 +
        thetaFour (periodRatio (1 - axisLambda u)) ^ 4
  simp only [sub_sub_cancel] at hc4
  exact ⟨(eq_div_iff (pow_ne_zero 2 hn)).mpr h2.symm,
    (eq_div_iff (pow_ne_zero 2 hn)).mpr h4.symm, h3,
    (by simpa only [add_comm] using theta_quartic (periodRatio_pos hp)),
    (eq_div_iff (pow_ne_zero 2 hcn)).mpr hc2.symm,
    (eq_div_iff (pow_ne_zero 2 hcn)).mpr hc4.symm, hc3,
    (by simpa only [add_comm] using theta_quartic (periodRatio_pos hpc))⟩

theorem axis_thetaTwo_sigma {u : ℝ} (hu : 0 < u) :
    thetaTwoNome (axisNome u)^2 = 4 * sqrt (axisNome u) * sigma₁ (axisNome u)^2 := by
  have hp := axisLambda_mem hu
  have hq : exp (-π * periodRatio (axisLambda u)) = axisNome u := by
    rw [axisNome, axisEll, neg_mul]
  have h : exp (-π * periodRatio (axisLambda u) / 4) ^ 2 = sqrt (axisNome u) := by
    rw [← hq, sqrt_eq_rpow, ← exp_mul, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [thetaTwoNome, (axis_nome_arguments u).1, thetaTwo_sigma₁ (periodRatio_pos hp), hq]
  rw [mul_pow, mul_pow, h]
  norm_num

theorem axisNome_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt axisNome (2 / axisAOne u * axisNome u) u := by
  have h := (axisEll_hasDerivAt hu).neg.exp
  change HasDerivAt axisNome _ u at h
  apply h.congr_deriv
  change axisNome u * -(-2 / axisAOne u) = _
  ring

theorem axisComplementNome_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt axisComplementNome (-2 / axisATwo u * axisComplementNome u) u := by
  have h := ((axisPeriod_hasDerivAt hu).const_mul (-π)).exp
  change HasDerivAt axisComplementNome _ u at h
  apply h.congr_deriv
  change axisComplementNome u * ((-π) * (2 / (π * axisATwo u))) =
    -2 / axisATwo u * axisComplementNome u
  field_simp [pi_ne_zero, (axisA_pos hu).2.ne']

theorem axis_nome_pullback {u : ℝ} (hu : 0 < u) (f : ℝ → ℝ) :
    (DifferentiableAt ℝ f (axisNome u) →
      deriv (fun x => f (axisNome x)) u = 2 / axisAOne u * parameterEuler f (axisNome u)) ∧
    (DifferentiableAt ℝ f (axisComplementNome u) →
      deriv (fun x => f (axisComplementNome x)) u =
        -2 / axisATwo u * parameterEuler f (axisComplementNome u)) := by
  constructor
  · intro hf
    have h := (hf.hasDerivAt.comp u (axisNome_hasDerivAt hu)).deriv
    change deriv (fun x => f (axisNome x)) u = _ at h
    rw [h, parameterEuler]
    ring
  · intro hf
    have h := (hf.hasDerivAt.comp u (axisComplementNome_hasDerivAt hu)).deriv
    change deriv (fun x => f (axisComplementNome x)) u = _ at h
    rw [h, parameterEuler]
    ring

theorem nomeEuler_log_pullback (f : ℝ → ℝ) (x : ℝ) :
    ((DifferentiableAt ℝ f (exp (-x))) →
      parameterEuler f (exp (-x)) = -deriv (fun t => f (exp (-t))) x) ∧
    ((DifferentiableAt ℝ f (exp (-π * x))) →
      parameterEuler f (exp (-π * x)) = -(1 / π) * deriv (fun t => f (exp (-π * t))) x) := by
  constructor
  · intro hf
    have h := (hf.hasDerivAt.comp x ((hasDerivAt_id x).neg.exp)).deriv
    change deriv (fun t => f (exp (-t))) x = _ at h
    simp only [Pi.neg_apply, id_eq] at h
    rw [h, parameterEuler]
    ring
  · intro hf
    have h := (hf.hasDerivAt.comp x (((hasDerivAt_id x).const_mul (-π)).exp)).deriv
    change deriv (fun t => f (exp (-π * t))) x = _ at h
    simp only [id_eq] at h
    rw [h, parameterEuler]
    field_simp [pi_ne_zero]

/-- The theta formulas for the two concrete squared zero modes. -/
theorem axis_nome_modes {u : ℝ} (hu : 0 < u) :
    let q := axisNome u
    let r := axisComplementNome u
    axisAOne u = 2 * thetaTwoNome q^2 * thetaThreeNome q^2 ∧
    axisAOne u = 8 * sqrt q * nomeTau q ∧
    axisAOne u / sinh u = thetaFourNome q^4 ∧
    axisAOne u * cosh u / sinh u = thetaThreeNome q^4 + thetaTwoNome q^4 ∧
    axisATwo u = 2 * thetaThreeNome r^2 * thetaFourNome r^2 ∧
    axisATwo u = 2 * nomePi r^2 ∧
    axisATwo u / sinh u = thetaTwoNome r^4 ∧
    axisATwo u * cosh u / sinh u = thetaThreeNome r^4 + thetaFourNome r^4 := by
  let p := axisLambda u
  let q := axisNome u
  let r := axisComplementNome u
  have hp := axisLambda_mem hu
  have hsp := sqrt_pos.mpr hp.1
  have hp1 := sub_pos.mpr hp.2
  obtain ⟨_, hs, hc⟩ := axisLambda_hyperbolic hu
  obtain ⟨ha₁, ha₂⟩ := axisA_formulas hu
  obtain ⟨hq₂, hq₄, hq₃, _, hr₂, hr₄, hr₃, _⟩ := axis_nome_inversions hu
  have hqv := periodRatio_pos hp
  have hrv := axisPeriod_pos hu
  have hq3pos : 0 < thetaThreeNome q := by
    rw [thetaThreeNome, (axis_nome_arguments u).1]
    exact gaussianTheta_positive 0 hqv
  have hr3pos : 0 < thetaThreeNome r := by
    rw [thetaThreeNome, (axis_nome_arguments u).2]
    exact gaussianTheta_positive 0 hrv
  have sqQ₂ : thetaTwoNome q^2 = sqrt p * thetaThreeNome q^2 :=
    ((eq_div_iff (pow_ne_zero 2 hq3pos.ne')).mp hq₂).symm
  have sqQ₄ : thetaFourNome q^2 = sqrt (1-p) * thetaThreeNome q^2 :=
    ((eq_div_iff (pow_ne_zero 2 hq3pos.ne')).mp hq₄).symm
  have sqR₂ : thetaTwoNome r^2 = sqrt (1-p) * thetaThreeNome r^2 :=
    ((eq_div_iff (pow_ne_zero 2 hr3pos.ne')).mp hr₂).symm
  have sqR₄ : thetaFourNome r^2 = sqrt p * thetaThreeNome r^2 :=
    ((eq_div_iff (pow_ne_zero 2 hr3pos.ne')).mp hr₄).symm
  have fourth (x b c : ℝ) (hx : 0 ≤ x) (h : b^2 = sqrt x * c^2) :
      b^4 = x * c^4 := by
    calc
      b^4 = (b^2)^2 := by ring
      _ = x * c^4 := by rw [h, mul_pow, sq_sqrt hx]; ring
  have q₂ := fourth p _ _ hp.1.le sqQ₂
  have q₄ := fourth (1-p) _ _ hp1.le sqQ₄
  have r₂ := fourth (1-p) _ _ hp1.le sqR₂
  have r₄ := fourth p _ _ hp.1.le sqR₄
  have hfirst : axisAOne u = 2 * thetaTwoNome q ^ 2 * thetaThreeNome q ^ 2 := by
    rw [ha₁, hq₃, sqQ₂]
    ring
  have hsecond : axisATwo u = 2 * thetaThreeNome r ^ 2 * thetaFourNome r ^ 2 := by
    rw [ha₂, hr₃, sqR₄]
    ring
  refine ⟨hfirst, ?_, ?_, ?_, hsecond, ?_, ?_, ?_⟩
  · rw [hfirst, axis_thetaTwo_sigma hu, nomeTau]
    ring
  · rw [ha₁, hq₃, hs, q₄]
    field_simp [hsp.ne', hp1.ne']
    rw [mul_comm]
  · rw [ha₁, hq₃, hs, hc, q₂]
    field_simp [hsp.ne', hp1.ne']
    ring
  · rw [hsecond, nomePi, mul_pow]
    ring
  · rw [ha₂, hr₃, hs, r₂]
    field_simp [hsp.ne', hp1.ne']
    rw [mul_comm]
  · rw [ha₂, hr₃, hs, hc, r₄]
    field_simp [hsp.ne', hp1.ne']
    ring

theorem axisR_nome_forms {u : ℝ} (hu : 0 < u) :
    4 * axisR u = axisAOne u * (axisATwo u - axisAOne u) ∧
    4 * axisR u = axisAOne u^2 * (axisEll u^2 - π^2) / π^2 ∧
    4 * axisR u = axisATwo u^2 * axisPeriod u^2 * (1 - axisPeriod u^2) := by
  obtain ⟨_, _, _, h₂, h₁⟩ := axisNome_period_relations hu
  have hR : 4 * axisR u = axisAOne u * (axisATwo u - axisAOne u) := by
    unfold axisR
    ring
  refine ⟨hR, ?_, ?_⟩
  · rw [hR, h₂]
    field_simp [pi_ne_zero]
  · rw [hR, h₁]
    ring

end
end PersymmetricExtremals.Chains.SineContinuum
