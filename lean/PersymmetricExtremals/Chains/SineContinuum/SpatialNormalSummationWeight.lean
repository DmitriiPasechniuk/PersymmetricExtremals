import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalModeEndpoints
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalSquareIntegrals

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- The product `F₁F₂` in the normal expansion. -/
def spatialNormalProduct (p : ℝ) : ℝ := hypergeometricF p*spatialNormalF₂ p

/-- The positive weight differentiated in the normal summation. -/
def spatialNormalSummationWeight (p : ℝ) : ℝ := spatialWeight p^2*(spatialNormalProduct p)^2

theorem spatialNormalProduct_ge_one {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) : 1≤spatialNormalProduct p :=
  one_le_mul_of_one_le_of_one_le (spatialNormal_hypergeometric_ge_one hp).1
    (spatialNormal_hypergeometric_ge_one hp).2

theorem spatialNormalProduct_hasDerivAt {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt spatialNormalProduct
      (deriv hypergeometricF p*spatialNormalF₂ p+hypergeometricF p*deriv spatialNormalF₂ p) p := by
  have h₁ := spatialNormalF₁_hasDerivAt hp
  have h₂ := spatialNormalF₂_hasDerivAt hp
  rw [h₁.deriv,h₂.deriv]
  exact h₁.mul h₂

theorem spatialNormalSummationWeight_hasDerivAt {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt spatialNormalSummationWeight
      ((1-2*p)*(spatialNormalProduct p)^2+2*spatialWeight p^2*spatialNormalProduct p*deriv spatialNormalProduct p) p := by
  have hP := spatialNormalProduct_hasDerivAt hp
  have hW : HasDerivAt (fun q => spatialWeight q^2) (1-2*p) p := by
    have h := (hasDerivAt_id p).mul ((hasDerivAt_id p).const_sub 1)
    apply (h.congr_deriv (by simp only [id_eq,one_mul]; ring)).congr_of_eventuallyEq
    exact eventually_of_mem (isOpen_Ioo.mem_nhds hp) fun _ hq =>
      sq_sqrt (mul_nonneg hq.1.le (sub_nonneg.mpr hq.2.le))
  rw [hP.deriv]
  have h := hW.mul (hP.pow 2)
  have hM : HasDerivAt spatialNormalSummationWeight _ p := h
  apply hM.congr_deriv
  try simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem spatialNormalSummationWeight_eq_ZOne (p : ℝ) :
    spatialNormalSummationWeight p=(16/π^2)*(spatialZOne p)^2 := by
  unfold spatialNormalSummationWeight spatialNormalProduct spatialNormalF₂ spatialZOne
  field_simp [pi_ne_zero]
  ring

private theorem spatialNormal_derivatives_weighted_bound {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    spatialWeight p^2*‖deriv hypergeometricF p‖≤1/π ∧
    spatialWeight p^2*‖deriv spatialNormalF₂ p‖≤1/π := by
  have hp' := reflect_mem hp
  have hF := (spatialNormal_reflected_parameter_bounds hp').2
  rw [(spatialNormalF₂_hasDerivAt hp').deriv,sub_sub_cancel,norm_neg] at hF
  have hG := (spatialNormal_reflected_parameter_bounds hp).2
  have hw : spatialWeight p^2=p*(1-p) := sq_sqrt (mul_nonneg hp.1.le hp'.1.le)
  refine ⟨?_,?_⟩
  · calc
      _ ≤ spatialWeight p^2*((1/π)/(1-p)) := mul_le_mul_of_nonneg_left hF (sq_nonneg _)
      _ = p/π := by rw [hw]; field_simp [hp'.1.ne',pi_ne_zero]
      _ ≤ _ := div_le_div_of_nonneg_right hp.2.le pi_pos.le
  · calc
      _ ≤ spatialWeight p^2*((1/π)/p) := mul_le_mul_of_nonneg_left hG (sq_nonneg _)
      _ = (1-p)/π := by rw [hw]; field_simp [hp.1.ne',pi_ne_zero]
      _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ hp.1.le) pi_pos.le

theorem spatialNormalSummationWeight_derivative_div {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    deriv spatialNormalSummationWeight p/spatialNormalProduct p =
      (1-2*p)*spatialNormalProduct p+2*spatialWeight p^2*deriv spatialNormalProduct p := by
  rw [(spatialNormalSummationWeight_hasDerivAt hp).deriv]
  field_simp [show spatialNormalProduct p≠0 by linarith [spatialNormalProduct_ge_one hp]]

/-- The derivative coefficient in the Wronskian summation is integrable at both endpoints. -/
theorem spatialNormalSummationWeight_derivative_integrable :
    IntegrableOn (fun p => deriv spatialNormalSummationWeight p/spatialNormalProduct p) (Ioo (0:ℝ) 1) volume := by
  have hF : ContinuousOn hypergeometricF (Ioo (0:ℝ) 1) :=
    fun _ hp => (spatialNormalF₁_hasDerivAt hp).continuousAt.continuousWithinAt
  have hG : ContinuousOn spatialNormalF₂ (Ioo (0:ℝ) 1) :=
    fun _ hp => (spatialNormalF₂_hasDerivAt hp).continuousAt.continuousWithinAt
  have hF' : ContinuousOn (deriv hypergeometricF) (Ioo (0:ℝ) 1) :=
    fun _ hp => (spatialHypergeometric_second_derivatives hp).1.continuousAt.continuousWithinAt
  have hG' : ContinuousOn (deriv spatialNormalF₂) (Ioo (0:ℝ) 1) :=
    fun _ hp => (spatialHypergeometric_second_derivatives hp).2.continuousAt.continuousWithinAt
  have hW : ContinuousOn spatialWeight (Ioo (0:ℝ) 1) :=
    fun _ hp => (spatialWeight_derivative_formula hp).continuousAt.continuousWithinAt
  have hP : ContinuousOn spatialNormalProduct (Ioo (0:ℝ) 1) := hF.mul hG
  have hP' : ContinuousOn (deriv spatialNormalProduct) (Ioo (0:ℝ) 1) :=
    ((hF'.mul hG).add (hF.mul hG')).congr fun _ hp => (spatialNormalProduct_hasDerivAt hp).deriv
  have hD : ContinuousOn (fun p => deriv spatialNormalSummationWeight p/spatialNormalProduct p) (Ioo (0:ℝ) 1) := by
    have hL : Continuous (fun p : ℝ => 1-2*p) := by fun_prop
    exact ((hL.continuousOn.mul hP).add (((hW.pow 2).const_mul 2).mul hP')).congr
      fun _ hp => spatialNormalSummationWeight_derivative_div hp
  have hI := spatialNormal_F_square_integrable
  have hIF : IntegrableOn hypergeometricF (Ioo (0:ℝ) 1) volume := by
    refine hI.1.mono' (hF.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    have hp' := (spatialNormal_hypergeometric_ge_one hp).1
    rw [Real.norm_of_nonneg (zero_le_one.trans hp')]
    exact (le_mul_of_one_le_right (zero_le_one.trans hp') hp').trans_eq (pow_two _).symm
  have hIG : IntegrableOn spatialNormalF₂ (Ioo (0:ℝ) 1) volume := by
    refine hI.2.mono' (hG.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    have hp' := (spatialNormal_hypergeometric_ge_one hp).2
    rw [Real.norm_of_nonneg (zero_le_one.trans hp')]
    exact (le_mul_of_one_le_right (zero_le_one.trans hp') hp').trans_eq (pow_two _).symm
  have hIP : IntegrableOn spatialNormalProduct (Ioo (0:ℝ) 1) volume := by
    refine ((hI.1.add hI.2).const_mul (1/2:ℝ)).mono' (hP.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    rw [Real.norm_of_nonneg (zero_le_one.trans (spatialNormalProduct_ge_one hp))]
    change hypergeometricF p*spatialNormalF₂ p≤(1/2)*((hypergeometricF p)^2+(spatialNormalF₂ p)^2)
    nlinarith only [sq_nonneg (hypergeometricF p-spatialNormalF₂ p)]
  refine (hIP.add ((hIF.add hIG).const_mul (2/π))).mono' (hD.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  have hF₀ := zero_le_one.trans (spatialNormal_hypergeometric_ge_one hp).1
  have hG₀ := zero_le_one.trans (spatialNormal_hypergeometric_ge_one hp).2
  have hB := spatialNormal_derivatives_weighted_bound hp
  have hA : ‖1-2*p‖≤1 := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith [hp.2],by linarith [hp.1]⟩
  rw [spatialNormalSummationWeight_derivative_div hp,(spatialNormalProduct_hasDerivAt hp).deriv]
  change _≤spatialNormalProduct p+(2/π)*(hypergeometricF p+spatialNormalF₂ p)
  calc
    _ ≤ ‖(1-2*p)*spatialNormalProduct p‖+
        ‖(2*spatialWeight p^2)*(deriv hypergeometricF p*spatialNormalF₂ p+
          hypergeometricF p*deriv spatialNormalF₂ p)‖ := norm_add_le _ _
    _ ≤ spatialNormalProduct p+(2*spatialWeight p^2)*
        (‖deriv hypergeometricF p‖*spatialNormalF₂ p+hypergeometricF p*‖deriv spatialNormalF₂ p‖) := by
      simp only [norm_mul,Real.norm_of_nonneg (zero_le_one.trans (spatialNormalProduct_ge_one hp)),
        Real.norm_of_nonneg (show 0≤2*spatialWeight p^2 by positivity)]
      refine add_le_add ((mul_le_mul_of_nonneg_right hA (zero_le_one.trans (spatialNormalProduct_ge_one hp))).trans_eq
        (one_mul _)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simpa only [norm_mul,Real.norm_of_nonneg hF₀,Real.norm_of_nonneg hG₀] using
        norm_add_le (deriv hypergeometricF p*spatialNormalF₂ p) (hypergeometricF p*deriv spatialNormalF₂ p)
    _ = spatialNormalProduct p+2*((spatialWeight p^2*‖deriv hypergeometricF p‖)*spatialNormalF₂ p+
        hypergeometricF p*(spatialWeight p^2*‖deriv spatialNormalF₂ p‖)) := by ring
    _ ≤ _ := by
      have h := add_le_add (mul_le_mul_of_nonneg_right hB.1 hG₀) (mul_le_mul_of_nonneg_left hB.2 hF₀)
      calc
        _ ≤ spatialNormalProduct p+2*((1/π)*spatialNormalF₂ p+hypergeometricF p*(1/π)) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h (by norm_num : 0≤(2:ℝ)))
        _ = _ := by ring

end
end PersymmetricExtremals.Chains.SineContinuum
