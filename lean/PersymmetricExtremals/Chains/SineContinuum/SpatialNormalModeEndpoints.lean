import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalSingleMode

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter Asymptotics
open scoped Topology Asymptotics

noncomputable section

private theorem spatialNormalReflected_tendsto :
    Tendsto (fun p : ℝ => 1-p) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h : Continuous (fun p : ℝ => 1-p) := continuous_const.sub continuous_id
    simpa only [sub_self] using (h.continuousAt (x := (1:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact sub_pos.mpr (show p<1 from hp)

theorem spatialNormal_reflected_parameter_bounds {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    ‖spatialNormalF₂ p‖≤(1+1/π)/p ∧ ‖deriv spatialNormalF₂ p‖≤(1/π)/p := by
  constructor
  · have hInv : 1≤p⁻¹ := (one_le_inv₀ hp.1).2 hp.2.le
    have hLog := log_le_sub_one_of_pos (inv_pos.mpr hp.1)
    rw [log_inv] at hLog
    have hF := (LegendreForm.parameter_value_bounds (Ioo_subset_Ico_self (reflect_mem hp))).2
    change spatialNormalF₂ p≤1-(1/π)*log (1-(1-p)) at hF
    rw [sub_sub_cancel] at hF
    rw [Real.norm_of_nonneg (zero_le_one.trans (spatialNormal_hypergeometric_ge_one hp).2),div_eq_mul_inv,
      add_mul,one_mul]
    have hl : -log p≤p⁻¹ := hLog.trans (sub_le_self _ zero_le_one)
    calc
      _ ≤ 1-(1/π)*log p := hF
      _ = 1+(1/π)*(-log p) := by ring
      _ ≤ _ := add_le_add hInv (mul_le_mul_of_nonneg_left hl (by positivity))
  · have hB := (LegendreForm.parameter_derivative_bounds (Ioo_subset_Ico_self (reflect_mem hp))).2.1
    rw [sub_sub_cancel] at hB
    rw [(spatialNormalF₂_hasDerivAt hp).deriv,norm_neg,
      Real.norm_of_nonneg (spatialHypergeometric_derivative_pos (reflect_mem hp)).le,
      (spatialNormalF₁_hasDerivAt (reflect_mem hp)).deriv]
    exact hB

private theorem spatialNormal_F_left_estimates :
    (hypergeometricF =O[𝓝[>] (0:ℝ)] fun _ : ℝ => (1:ℝ)) ∧
    (deriv hypergeometricF =O[𝓝[>] (0:ℝ)] fun _ : ℝ => (1:ℝ)) ∧
    (spatialNormalF₂ =O[𝓝[>] (0:ℝ)] fun p : ℝ => p⁻¹) ∧
    (deriv spatialNormalF₂ =O[𝓝[>] (0:ℝ)] fun p : ℝ => p⁻¹) := by
  refine ⟨((F_derivative_series (p := 0) (by norm_num)).continuousAt.continuousWithinAt
    (s := Ioi (0:ℝ))).tendsto.isBigO_one (F := ℝ),?_,?_,?_⟩
  · have h := ((F_second_derivative_series (p := 0) (by norm_num)).continuousAt.continuousWithinAt
      (s := Ioi (0:ℝ))).tendsto.isBigO_one (F := ℝ)
    refine h.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
    exact (spatialNormalF₁_hasDerivAt hp).deriv.symm
  · refine IsBigO.of_bound (1+1/π) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
    simpa only [Real.norm_of_nonneg (inv_nonneg.mpr hp.1.le),div_eq_mul_inv] using
      (spatialNormal_reflected_parameter_bounds hp).1
  · refine IsBigO.of_bound (1/π) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
    simpa only [Real.norm_of_nonneg (inv_nonneg.mpr hp.1.le),div_eq_mul_inv] using
      (spatialNormal_reflected_parameter_bounds hp).2

private theorem spatialNormal_F_right_estimates :
    (spatialNormalF₂ =O[𝓝[<] (1:ℝ)] fun _ : ℝ => (1:ℝ)) ∧
    (deriv spatialNormalF₂ =O[𝓝[<] (1:ℝ)] fun _ : ℝ => (1:ℝ)) ∧
    (hypergeometricF =O[𝓝[<] (1:ℝ)] fun p : ℝ => (1-p)⁻¹) ∧
    (deriv hypergeometricF =O[𝓝[<] (1:ℝ)] fun p : ℝ => (1-p)⁻¹) := by
  have h := spatialNormal_F_left_estimates
  refine ⟨h.1.comp_tendsto spatialNormalReflected_tendsto,?_,?_,?_⟩
  · refine ((h.2.1.comp_tendsto spatialNormalReflected_tendsto).neg_left).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with p hp
    exact (spatialNormalF₂_hasDerivAt hp).deriv.symm
  · refine (h.2.2.1.comp_tendsto spatialNormalReflected_tendsto).congr_left ?_
    intro p
    simp [Function.comp_apply,spatialNormalF₂]
  · refine ((h.2.2.2.comp_tendsto spatialNormalReflected_tendsto).neg_left).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with p hp
    change -deriv spatialNormalF₂ (1-p)=deriv hypergeometricF p
    rw [(spatialNormalF₂_hasDerivAt (reflect_mem hp)).deriv,sub_sub_cancel,neg_neg]

theorem spatialNormal_continuous_legendre_deriv (j : ℕ) : Continuous (deriv (legendreValue j)) := by
  have e : deriv (legendreValue j)=fun p => (shifted j).derivative.eval p := by
    funext p
    have h : HasDerivAt (legendreValue j) ((shifted j).derivative.eval p) p := (shifted j).hasDerivAt p
    exact h.deriv
  rw [e]
  exact (shifted j).derivative.continuous

/-- The endpoint orders for the two Wronskians of each Legendre mode. -/
theorem spatialNormal_wronskians_endpoint_orders (j : ℕ) :
    (spatialNormalWronskian hypergeometricF j =O[𝓝[>] (0:ℝ)] fun _ : ℝ => (1:ℝ)) ∧
    (spatialNormalWronskian spatialNormalF₂ j =O[𝓝[>] (0:ℝ)] fun p : ℝ => p⁻¹) ∧
    (spatialNormalWronskian hypergeometricF j =O[𝓝[<] (1:ℝ)] fun p : ℝ => (1-p)⁻¹) ∧
    (spatialNormalWronskian spatialNormalF₂ j =O[𝓝[<] (1:ℝ)] fun _ : ℝ => (1:ℝ)) := by
  have h₀ : Continuous (legendreValue j) := (shifted j).continuous
  have h₁ := spatialNormal_continuous_legendre_deriv j
  have hL₀ := ((h₀.continuousAt (x := (0:ℝ))).continuousWithinAt (s := Ioi (0:ℝ))).tendsto.isBigO_one (F := ℝ)
  have hL₁ := ((h₁.continuousAt (x := (0:ℝ))).continuousWithinAt (s := Ioi (0:ℝ))).tendsto.isBigO_one (F := ℝ)
  have hR₀ := ((h₀.continuousAt (x := (1:ℝ))).continuousWithinAt (s := Iio (1:ℝ))).tendsto.isBigO_one (F := ℝ)
  have hR₁ := ((h₁.continuousAt (x := (1:ℝ))).continuousWithinAt (s := Iio (1:ℝ))).tendsto.isBigO_one (F := ℝ)
  have ⟨hF₁,hD₁,hF₂,hD₂⟩ := spatialNormal_F_left_estimates
  have ⟨hG₂,hE₂,hG₁,hE₁⟩ := spatialNormal_F_right_estimates
  unfold spatialNormalWronskian
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [mul_one] using (hF₁.mul hL₁).sub (hD₁.mul hL₀)
  · simpa only [mul_one] using (hF₂.mul hL₁).sub (hD₂.mul hL₀)
  · simpa only [mul_one] using (hG₁.mul hR₁).sub (hE₁.mul hR₀)
  · simpa only [mul_one] using (hG₂.mul hR₁).sub (hE₂.mul hR₀)

private theorem spatialNormal_weight_square_orders :
    ((fun p => spatialWeight p^2) =O[𝓝[>] (0:ℝ)] fun p : ℝ => p) ∧
    ((fun p => spatialWeight p^2) =O[𝓝[<] (1:ℝ)] fun p : ℝ => 1-p) := by
  refine ⟨IsBigO.of_bound 1 ?_,IsBigO.of_bound 1 ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hp.1.le,one_mul,
      show spatialWeight p^2=p*(1-p) from sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))]
    exact mul_le_of_le_one_right hp.1.le (sub_le_self _ hp.1.le)
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (sub_nonneg.mpr hp.2.le),one_mul,
      show spatialWeight p^2=p*(1-p) from sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hp.2.le) hp.2.le

/-- Each normal primitive has zero boundary value at the endpoint used for integration. -/
theorem spatialNormal_mode_primitive_limits (j : ℕ) :
    let F₁ := hypergeometricF
    let F₂ := spatialNormalF₂
    let W₁ := spatialNormalWronskian F₁ j
    let W₂ := spatialNormalWronskian F₂ j
    let L := legendreValue j
    Tendsto (fun p => spatialWeight p^2*L p*W₁ p/F₂ p) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun p => spatialWeight p^2*L p*W₂ p/F₁ p) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    Tendsto (fun p => spatialWeight p^4*W₁ p*W₂ p) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun p => spatialWeight p^4*W₁ p*W₂ p) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  dsimp only
  have hC : Continuous (legendreValue j) := (shifted j).continuous
  have hL := ((hC.continuousAt (x := (0:ℝ))).continuousWithinAt (s := Ioi (0:ℝ))).tendsto.isBigO_one (F := ℝ)
  have hR := ((hC.continuousAt (x := (1:ℝ))).continuousWithinAt (s := Iio (1:ℝ))).tendsto.isBigO_one (F := ℝ)
  obtain ⟨hW₁L,hW₂L,hW₁R,hW₂R⟩ := spatialNormal_wronskians_endpoint_orders j
  obtain ⟨hwL,hwR⟩ := spatialNormal_weight_square_orders
  have hLD : (fun p => (spatialNormalF₂ p)⁻¹) =O[𝓝[>] (0:ℝ)] (fun _ : ℝ => (1:ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
    have h := (spatialNormal_hypergeometric_ge_one hp).2
    have hP : 0<spatialNormalF₂ p := zero_lt_one.trans_le h
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hP.le),norm_one,one_mul]
    exact (inv_le_one₀ hP).2 h
  have hRD : (fun p => (hypergeometricF p)⁻¹) =O[𝓝[<] (1:ℝ)] (fun _ : ℝ => (1:ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with p hp
    have h := (spatialNormal_hypergeometric_ge_one hp).1
    have hP : 0<hypergeometricF p := zero_lt_one.trans_le h
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hP.le),norm_one,one_mul]
    exact (inv_le_one₀ hP).2 h
  have hIdL : (fun p : ℝ => p) =o[𝓝[>] (0:ℝ)] (fun _ : ℝ => (1:ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (continuousWithinAt_id : ContinuousWithinAt (fun p : ℝ => p) (Ioi 0) 0).tendsto
  have hIdR : (fun p : ℝ => 1-p) =o[𝓝[<] (1:ℝ)] (fun _ : ℝ => (1:ℝ)) := by
    apply (isLittleO_one_iff ℝ).mpr
    have h : Continuous (fun p : ℝ => 1-p) := continuous_const.sub continuous_id
    simpa only [sub_self] using ((h.continuousAt (x := (1:ℝ))).continuousWithinAt (s := Iio 1)).tendsto
  refine ⟨(isLittleO_one_iff ℝ).mp (IsBigO.trans_isLittleO ?_ hIdL),
    (isLittleO_one_iff ℝ).mp (IsBigO.trans_isLittleO ?_ hIdR),
    (isLittleO_one_iff ℝ).mp (IsBigO.trans_isLittleO ?_ hIdL),
    (isLittleO_one_iff ℝ).mp (IsBigO.trans_isLittleO ?_ hIdR)⟩
  · simpa only [div_eq_mul_inv,mul_one] using ((hwL.mul hL).mul hW₁L).mul hLD
  · simpa only [div_eq_mul_inv,mul_one] using ((hwR.mul hR).mul hW₂R).mul hRD
  · refine (((hwL.mul hwL).mul hW₁L).mul hW₂L).congr' (Eventually.of_forall fun p => by ring) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
    field_simp [hp.1.ne']
  · refine (((hwR.mul hwR).mul hW₁R).mul hW₂R).congr' (Eventually.of_forall fun p => by ring) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with p hp
    field_simp [(sub_pos.mpr hp.2).ne']

end
end PersymmetricExtremals.Chains.SineContinuum
