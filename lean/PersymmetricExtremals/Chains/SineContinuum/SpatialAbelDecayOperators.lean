import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelDensitySharpDerivative
import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelDensityWeightedFlux

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory
noncomputable section

private def q (v : ℝ) : ℝ := v*(1-v)

private def q₁ (v : ℝ) : ℝ := 1-2*v

private theorem q_derivative (v : ℝ) : HasDerivAt q (q₁ v) v := by
  have h := (hasDerivAt_id v).mul ((hasDerivAt_id v).const_sub (1:ℝ))
  apply h.congr_deriv
  dsimp only [q₁,id_eq]
  ring

private theorem q₁_derivative (v : ℝ) : HasDerivAt q₁ (-2) v := by
  have h := ((hasDerivAt_id v).const_mul (2:ℝ)).const_sub 1
  apply h.congr_deriv
  norm_num

private abbrev J := spatialAbelDensityDerivative

private def decayG₁ (v : ℝ) : ℝ := q v*J 3 v+2*q₁ v*J 2 v-2*J 1 v

private def decayG₂ (v : ℝ) : ℝ := q v*J 4 v+3*q₁ v*J 3 v-6*J 2 v

private theorem decayG_eq :
    spatialAbelDensityOperator = fun v => q v*J 2 v+q₁ v*J 1 v := by
  funext v
  change (1-2*v)*(spatialAbelConvolutionMoment 0 v+v*spatialAbelConvolutionMoment 1 v)+
    v*(1-v)*(2*spatialAbelConvolutionMoment 1 v+v*spatialAbelConvolutionMoment 2 v)=_
  simp [q,q₁,J,spatialAbelDensityDerivative]
  ring

theorem spatialAbelDecay_G_hasDerivAt {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    HasDerivAt spatialAbelDensityOperator (decayG₁ v) v := by
  rw [decayG_eq]
  have h := ((q_derivative v).mul (spatialAbelDensityDerivative_hasDerivAt 2 hv)).add
    ((q₁_derivative v).mul (spatialAbelDensityDerivative_hasDerivAt 1 hv))
  apply h.congr_deriv
  unfold decayG₁
  ring

private theorem decayG₁_hasDerivAt {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    HasDerivAt decayG₁ (decayG₂ v) v := by
  have h := (((q_derivative v).mul (spatialAbelDensityDerivative_hasDerivAt 3 hv)).add
    (((q₁_derivative v).const_mul (2:ℝ)).mul (spatialAbelDensityDerivative_hasDerivAt 2 hv))).sub
      ((spatialAbelDensityDerivative_hasDerivAt 1 hv).const_mul 2)
  apply h.congr_deriv
  unfold decayG₂
  ring

/-- The flux `v (1-v) G′` associated to the weighted density operator `G`. -/
def spatialAbelDecayFlux (v : ℝ) : ℝ := q v*decayG₁ v

/-- The derivative of the flux, with its endpoint value supplied by the convolution moments. -/
def spatialAbelDecayFluxDerivative (v : ℝ) : ℝ := q v*decayG₂ v+q₁ v*decayG₁ v

theorem spatialAbelDecay_H_hasDerivAt {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    HasDerivAt spatialAbelDecayFlux (spatialAbelDecayFluxDerivative v) v := by
  have h := (q_derivative v).mul (decayG₁_hasDerivAt hv)
  apply h.congr_deriv
  unfold spatialAbelDecayFluxDerivative
  ring

theorem spatialAbelDecay_H_eq_flux {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    spatialAbelDecayFlux v = v*(1-v)*deriv spatialAbelDensityOperator v := by
  rw [(spatialAbelDecay_G_hasDerivAt hv).deriv]
  rfl

theorem spatialAbelDecay_H_one : spatialAbelDecayFlux 1 = 0 := by simp [spatialAbelDecayFlux,q]

private theorem q_continuous : Continuous q :=
  continuous_id.mul (continuous_const.sub continuous_id)

private theorem q₁_continuous : Continuous q₁ :=
  continuous_const.sub (continuous_id.const_mul 2)

theorem spatialAbelDecay_G_continuousOn :
    ContinuousOn spatialAbelDensityOperator (Ioc (0:ℝ) 1) := by
  rw [decayG_eq]
  exact (q_continuous.continuousOn.mul (spatialAbelDensityDerivative_continuousOn 2)).add
    (q₁_continuous.continuousOn.mul (spatialAbelDensityDerivative_continuousOn 1))

private theorem decayG₁_continuousOn : ContinuousOn decayG₁ (Ioc (0:ℝ) 1) :=
  ((q_continuous.continuousOn.mul (spatialAbelDensityDerivative_continuousOn 3)).add
    ((q₁_continuous.continuousOn.const_mul 2).mul (spatialAbelDensityDerivative_continuousOn 2))).sub
      ((spatialAbelDensityDerivative_continuousOn 1).const_mul 2)

private theorem decayG₂_continuousOn : ContinuousOn decayG₂ (Ioc (0:ℝ) 1) :=
  ((q_continuous.continuousOn.mul (spatialAbelDensityDerivative_continuousOn 4)).add
    ((q₁_continuous.continuousOn.const_mul 3).mul (spatialAbelDensityDerivative_continuousOn 3))).sub
      ((spatialAbelDensityDerivative_continuousOn 2).const_mul 6)

theorem spatialAbelDecay_H_continuousOn :
    ContinuousOn spatialAbelDecayFlux (Ioc (0:ℝ) 1) :=
  q_continuous.continuousOn.mul decayG₁_continuousOn

theorem spatialAbelDecay_F_continuousOn :
    ContinuousOn spatialAbelDecayFluxDerivative (Ioc (0:ℝ) 1) :=
  (q_continuous.continuousOn.mul decayG₂_continuousOn).add
    (q₁_continuous.continuousOn.mul decayG₁_continuousOn)

private theorem scaledDensity_norm_bounds (v : ℝ) (hv : v∈Ioc (0:ℝ) 1) {A : ℝ} (hA : 0≤A)
    (h : ∀ n : ℕ, 1≤n → n≤4 → ‖J n v‖≤A*v^(1/2-(n:ℝ))*(1-log v)^2) :
    ‖spatialAbelDensityOperator v‖ ≤ 2*A*v^(-(1/2:ℝ))*(1-log v)^2 ∧
    ‖spatialAbelDecayFlux v‖ ≤ 5*A*v^(-(1/2:ℝ))*(1-log v)^2 ∧
    ‖spatialAbelDecayFluxDerivative v‖ ≤ 15*A*v^(-(3/2:ℝ))*(1-log v)^2 := by
  let X (a : ℝ) := A*v^a*(1-log v)^2
  have hAnti {a b : ℝ} (hab : a≤b) : X b≤X a :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hv.1 hv.2 hab) hA) (sq_nonneg _)
  have hq : 0≤q v := mul_nonneg hv.1.le (sub_nonneg.mpr hv.2)
  have hqv : q v≤v := mul_le_of_le_one_right hv.1.le (by linarith [hv.1])
  have hq₁ : ‖q₁ v‖≤1 := by
    rw [Real.norm_eq_abs,abs_le]
    unfold q₁
    constructor <;> linarith [hv.1,hv.2]
  have hQ {y e : ℝ} (he : ‖y‖≤X e) : ‖q v*y‖≤X (e+1) := by
    rw [norm_mul,Real.norm_of_nonneg hq]
    refine (mul_le_mul hqv he (norm_nonneg _) hv.1.le).trans_eq ?_
    unfold X
    rw [rpow_add hv.1,rpow_one]
    ring
  have hQ₁ {y e : ℝ} (he : ‖y‖≤X e) : ‖q₁ v*y‖≤X e := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq₁).trans he
  have hJ₁ : ‖J 1 v‖≤X (-(1/2:ℝ)) := by
    have h0 := h 1 (by decide) (by decide)
    rwa [show (1/2:ℝ)-((1:ℕ):ℝ)= -(1/2:ℝ) by norm_num] at h0
  have hJ₂ : ‖J 2 v‖≤X (-(3/2:ℝ)) := by
    have h0 := h 2 (by decide) (by decide)
    rwa [show (1/2:ℝ)-((2:ℕ):ℝ)= -(3/2:ℝ) by norm_num] at h0
  have hJ₃ : ‖J 3 v‖≤X (-(5/2:ℝ)) := by
    have h0 := h 3 (by decide) (by decide)
    rwa [show (1/2:ℝ)-((3:ℕ):ℝ)= -(5/2:ℝ) by norm_num] at h0
  have hJ₄ : ‖J 4 v‖≤X (-(7/2:ℝ)) := by
    have h0 := h 4 (by decide) (by decide)
    rwa [show (1/2:ℝ)-((4:ℕ):ℝ)= -(7/2:ℝ) by norm_num] at h0
  have hG : ‖spatialAbelDensityOperator v‖≤2*X (-(1/2:ℝ)) := by
    rw [decayG_eq]
    have h0 := hQ hJ₂
    rw [show -(3/2:ℝ)+1= -(1/2:ℝ) by norm_num] at h0
    exact (norm_add_le _ _).trans ((add_le_add h0 (hQ₁ hJ₁)).trans_eq (by ring))
  have hG₁ : ‖decayG₁ v‖≤5*X (-(3/2:ℝ)) := by
    have h0 := hQ hJ₃
    rw [show -(5/2:ℝ)+1= -(3/2:ℝ) by norm_num] at h0
    have h₁ : ‖2*q₁ v*J 2 v‖ ≤ 2*X (-(3/2:ℝ)) := by
      rw [mul_assoc,norm_mul,show ‖(2:ℝ)‖=2 by norm_num]
      exact mul_le_mul_of_nonneg_left (hQ₁ hJ₂) (by norm_num)
    have h₂ : ‖2*J 1 v‖ ≤ 2*X (-(3/2:ℝ)) := by
      rw [norm_mul,show ‖(2:ℝ)‖=2 by norm_num]
      exact mul_le_mul_of_nonneg_left (hJ₁.trans (hAnti (by norm_num))) (by norm_num)
    unfold decayG₁
    exact (norm_sub_le _ _).trans
      ((add_le_add ((norm_add_le _ _).trans (add_le_add h0 h₁)) h₂).trans_eq (by ring))
  have hG₂ : ‖decayG₂ v‖≤10*X (-(5/2:ℝ)) := by
    have h0 := hQ hJ₄
    rw [show -(7/2:ℝ)+1= -(5/2:ℝ) by norm_num] at h0
    have h₁ : ‖3*q₁ v*J 3 v‖ ≤ 3*X (-(5/2:ℝ)) := by
      rw [mul_assoc,norm_mul,show ‖(3:ℝ)‖=3 by norm_num]
      exact mul_le_mul_of_nonneg_left (hQ₁ hJ₃) (by norm_num)
    have h₂ : ‖6*J 2 v‖ ≤ 6*X (-(5/2:ℝ)) := by
      rw [norm_mul,show ‖(6:ℝ)‖=6 by norm_num]
      exact mul_le_mul_of_nonneg_left (hJ₂.trans (hAnti (by norm_num))) (by norm_num)
    unfold decayG₂
    exact (norm_sub_le _ _).trans
      ((add_le_add ((norm_add_le _ _).trans (add_le_add h0 h₁)) h₂).trans_eq (by ring))
  refine ⟨hG.trans_eq (by unfold X; ring),?_,?_⟩
  · have he : ‖q v*decayG₁ v‖≤5*X (-(1/2:ℝ)) := by
      rw [norm_mul,Real.norm_of_nonneg hq]
      refine (mul_le_mul hqv hG₁ (norm_nonneg _) hv.1.le).trans_eq ?_
      unfold X
      have hr : v*v^(-(3/2:ℝ))=v^(-(1/2:ℝ)) := by
        rw [show -(1/2:ℝ)=1+(-(3/2:ℝ)) by norm_num,rpow_add hv.1,rpow_one]
      rw [← hr]
      ring
    exact he.trans_eq (by unfold X; ring)
  · have he : ‖q v*decayG₂ v‖≤10*X (-(3/2:ℝ)) := by
      rw [norm_mul,Real.norm_of_nonneg hq]
      refine (mul_le_mul hqv hG₂ (norm_nonneg _) hv.1.le).trans_eq ?_
      unfold X
      have hr : v*v^(-(5/2:ℝ))=v^(-(3/2:ℝ)) := by
        rw [show -(3/2:ℝ)=1+(-(5/2:ℝ)) by norm_num,rpow_add hv.1,rpow_one]
      rw [← hr]
      ring
    have h₁ : ‖q₁ v*decayG₁ v‖≤5*X (-(3/2:ℝ)) := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq₁).trans hG₁
    unfold spatialAbelDecayFluxDerivative
    exact (norm_add_le _ _).trans ((add_le_add he h₁).trans_eq (by unfold X; ring))

theorem spatialAbelDecay_pointwise_bounds :
    ∃ A : ℝ, 0≤A ∧ ∀ v∈Ioc (0:ℝ) 1,
      ‖spatialAbelDensityOperator v‖≤2*A*v^(-(1/2:ℝ))*(1-log v)^2 ∧
      ‖spatialAbelDecayFlux v‖≤5*A*v^(-(1/2:ℝ))*(1-log v)^2 ∧
      ‖spatialAbelDecayFluxDerivative v‖≤15*A*v^(-(3/2:ℝ))*(1-log v)^2 := by
  obtain ⟨A₁,h₁,hA₁⟩ := spatialAbelDensityDerivative_log_bound 1
  obtain ⟨A₂,h₂,hA₂⟩ := spatialAbelDensityDerivative_log_bound 2
  obtain ⟨A₃,h₃,hA₃⟩ := spatialAbelDensityDerivative_log_bound 3
  obtain ⟨A₄,h₄,hA₄⟩ := spatialAbelDensityDerivative_log_bound 4
  let A := A₁+A₂+A₃+A₄
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨A,hA,fun v hv => scaledDensity_norm_bounds v hv hA ?_⟩
  intro n hn hn'
  have h : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  have hC {B : ℝ} (hBA : B≤A) :
      B*v^(1/2-(n:ℝ))*(1-log v)^2 ≤ A*v^(1/2-(n:ℝ))*(1-log v)^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBA (rpow_nonneg hv.1.le _)) (sq_nonneg _)
  rcases h with rfl|rfl|rfl|rfl
  · exact (hA₁ v hv).trans (hC (by dsimp [A]; linarith))
  · exact (hA₂ v hv).trans (hC (by dsimp [A]; linarith))
  · exact (hA₃ v hv).trans (hC (by dsimp [A]; linarith))
  · exact (hA₄ v hv).trans (hC (by dsimp [A]; linarith))

end
end PersymmetricExtremals.Chains.SineContinuum
