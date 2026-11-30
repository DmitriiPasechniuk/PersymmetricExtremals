import PersymmetricExtremals.Chains.StringMeasure.BridgeOperator
import PersymmetricExtremals.Chains.StringMeasure.StringTheta
import Mathlib.Analysis.Normed.Ring.Units

namespace PersymmetricExtremals.Chains.StringMeasure

open Set MeasureTheory Real
open scoped ENNReal InnerProductSpace Ring

noncomputable section

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

theorem bridgeSampling_opNorm : ‖bridgeSampling θ‖ ≤ 1 := by
  have h : ‖bridgeCovariance θ‖ ≤ 1 := by
    rw [bridgeCovariance_eq_integral]
    apply (norm_integral_le_integral_norm _).trans_eq
    simp only [InnerProductSpace.norm_rankOne, bridgeRepresenter_norm, one_mul,
      integral_const, probReal_univ, one_smul]
  rw [bridgeCovariance, ContinuousLinearMap.norm_adjoint_comp_self] at h
  nlinarith [norm_nonneg (bridgeSampling θ)]

theorem one_sub_bridgeIntegralOperator_opNorm :
    ‖(1 : BridgeL2 θ →L[ℝ] BridgeL2 θ)-bridgeIntegralOperator θ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  let A := bridgeSampling θ
  have hA : ‖A‖ ≤ 1 := bridgeSampling_opNorm θ
  have hKu : ‖bridgeIntegralOperator θ u‖ ≤ ‖A.adjoint u‖ := by
    calc
      _ ≤ ‖A‖ * ‖A.adjoint u‖ := A.le_opNorm _
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hA
  have hQ : ⟪u, bridgeIntegralOperator θ u⟫_ℝ = ‖A.adjoint u‖^2 := by
    rw [bridgeIntegralOperator, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  have hs := norm_sub_sq_real u (bridgeIntegralOperator θ u)
  rw [hQ] at hs
  change ‖u - bridgeIntegralOperator θ u‖ ≤ 1 * ‖u‖
  rw [one_mul]
  have hKsq := pow_le_pow_left₀ (norm_nonneg _) hKu 2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)

def bridgeShift (h : ℝ) : BridgeL2 θ →L[ℝ] BridgeL2 θ :=
  1 + h • bridgeIntegralOperator θ

theorem bridgeShift_isUnit {h : ℝ} (hh : 0 ≤ h) : IsUnit (bridgeShift θ h) := by
  let c := h/(1+h)
  let K := bridgeIntegralOperator θ
  have hp : 0 < 1+h := by linarith
  have hc : 0 ≤ c := div_nonneg hh hp.le
  have hlt : c < 1 := (div_lt_one hp).2 (by linarith)
  have hnorm : ‖c • (1-K)‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hc]
    exact (mul_le_of_le_one_right hc (one_sub_bridgeIntegralOperator_opNorm θ)).trans_lt hlt
  let u := Units.oneSub (c • (1-K)) hnorm
  have hscalar : (1+h)*c = h := by
    dsimp only [c]
    field_simp [hp.ne']
  have he : (1+h) • (1-c • (1-K)) = bridgeShift θ h := by
    rw [smul_sub, smul_smul, hscalar, smul_sub, add_smul, one_smul, bridgeShift]
    change 1+h • 1-(h • 1-h • K) = 1+h • K
    abel
  let k : (BridgeL2 θ →L[ℝ] BridgeL2 θ)ˣ := {
    val := (1+h) • 1
    inv := (1+h)⁻¹ • 1
    val_inv := by
      apply ContinuousLinearMap.ext
      intro x
      change (1+h) • ((1+h)⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    inv_val := by
      apply ContinuousLinearMap.ext
      intro x
      change (1+h)⁻¹ • ((1+h) • x) = x
      rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul] }
  refine ⟨k*u, Eq.trans ?_ he⟩
  apply ContinuousLinearMap.ext
  intro x
  rfl

def bridgeInverse (h : ℝ) : BridgeL2 θ →L[ℝ] BridgeL2 θ := (bridgeShift θ h)⁻¹ʳ

theorem bridgeShift_inverse_apply {h : ℝ} (hh : 0 ≤ h) (u : BridgeL2 θ) :
    bridgeShift θ h (bridgeInverse θ h u) = u := by
  have he := Ring.mul_inverse_cancel (bridgeShift θ h) (bridgeShift_isUnit θ hh)
  exact congrArg (fun T : BridgeL2 θ →L[ℝ] BridgeL2 θ => T u) he

theorem bridgeInverse_quadratic_nonneg {h : ℝ} (hh : 0 ≤ h) (u : BridgeL2 θ) :
    0 ≤ ⟪u, bridgeInverse θ h u⟫_ℝ := by
  let v := bridgeInverse θ h u
  have he : bridgeShift θ h v = u := bridgeShift_inverse_apply θ hh u
  change 0 ≤ ⟪u, v⟫_ℝ
  rw [← he]
  change 0 ≤ ⟪v + h • bridgeIntegralOperator θ v, v⟫_ℝ
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hh ((bridgeIntegralOperator_positive θ).2 v))

private theorem bridgeTest_cut_measurable (p : UnitPoint) :
    Measurable (fun s : UnitPoint => bridgeTest p s) := by
  have h : Measurable (fun s : UnitPoint => if (p : ℝ) < s then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_subtype_coe)
      measurable_const measurable_const
  have hw : Measurable (fun s : UnitPoint => bridgeWeight s) := by
    unfold bridgeWeight
    fun_prop
  convert (measurable_subtype_coe.sub h).div hw using 1
  funext s
  simp only [bridgeTest, indicator_apply, mem_Iio, Pi.div_apply, Pi.sub_apply]

private theorem bridgeWeight_lower {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    s*(1-s) ≤ bridgeWeight s := by
  have hp : 0 ≤ s*(1-s) := mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)
  have h₁ : bridgeWeight s ≤ 1 := by
    have h : s*(1-s) ≤ 1 := by nlinarith [sq_nonneg (s - (1/2 : ℝ))]
    simpa only [bridgeWeight, sqrt_one] using sqrt_le_sqrt h
  calc
    _ = bridgeWeight s*bridgeWeight s := by rw [← pow_two, bridgeWeight, sq_sqrt hp]
    _ ≤ _ := mul_le_of_le_one_right (bridgeWeight_pos hs).le h₁

theorem bridgeCut_memLp (p : UnitPoint) : MemLp (fun s : UnitPoint => bridgeTest p s) 2 θ := by
  let x : ℝ := p
  have hx₀ : 0 < x := p.property.1
  have hx₁ : 0 < 1-x := sub_pos.mpr p.property.2
  refine MemLp.of_bound (bridgeTest_cut_measurable p).aestronglyMeasurable (1/x+1/(1-x))
    (Filter.Eventually.of_forall fun s => ?_)
  have hW := bridgeWeight_pos s.property
  let r : ℝ := s
  have hr : 0 < r := s.property.1
  have hr' : 0 < 1-r := sub_pos.mpr s.property.2
  rw [Real.norm_eq_abs]
  unfold bridgeTest
  rw [abs_div, abs_of_pos hW, indicator_apply]
  by_cases h : x < r
  · have hps : (p : ℝ) < (s : ℝ) := h
    simp only [mem_Iio, hps, ite_true]
    rw [abs_of_nonpos (sub_nonpos.mpr s.property.2.le)]
    calc
      _ = (1-r)/bridgeWeight r := by ring
      _ ≤ (1-r)/(r*(1-r)) := div_le_div_of_nonneg_left hr'.le (mul_pos hr hr')
        (bridgeWeight_lower s.property)
      _ = 1/r := by field_simp [hr.ne', hr'.ne']
      _ ≤ 1/x := one_div_le_one_div_of_le hx₀ h.le
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hps : ¬(p : ℝ) < (s : ℝ) := h
    simp only [mem_Iio, hps, ite_false, sub_zero]
    rw [abs_of_pos hr]
    calc
      _ ≤ r/(r*(1-r)) := div_le_div_of_nonneg_left hr.le (mul_pos hr hr')
        (bridgeWeight_lower s.property)
      _ = 1/(1-r) := by field_simp [hr.ne', hr'.ne']
      _ ≤ 1/(1-x) := one_div_le_one_div_of_le hx₁ (sub_le_sub_left (le_of_not_gt h) _)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

def bridgeCut (p : UnitPoint) : BridgeL2 θ :=
  (bridgeCut_memLp θ p).toLp (fun s => bridgeTest p s)

def bridgeDiagonal (h : ℝ) (p : UnitPoint) : ℝ :=
  1+h*⟪bridgeCut θ p, bridgeInverse θ h (bridgeCut θ p)⟫_ℝ

theorem bridgeDiagonal_ge_one {h : ℝ} (hh : 0 ≤ h) (p : UnitPoint) :
    1 ≤ bridgeDiagonal θ h p :=
  le_add_of_nonneg_right (mul_nonneg hh (bridgeInverse_quadratic_nonneg θ hh (bridgeCut θ p)))

/-- The energy functional uses the density of the absolutely continuous part. -/
def measureEnergy (h : ℝ) : ℝ≥0∞ :=
  ∫⁻ p : UnitPoint, ENNReal.ofReal (bridgeWeight p*(bridgeDiagonal θ h p)^2) /
    ENNReal.ofReal (sqrt (((θ.map Subtype.val).rnDeriv volume p).toReal))
      ∂(volume.comap (Subtype.val : UnitPoint → ℝ))

end
end PersymmetricExtremals.Chains.StringMeasure
