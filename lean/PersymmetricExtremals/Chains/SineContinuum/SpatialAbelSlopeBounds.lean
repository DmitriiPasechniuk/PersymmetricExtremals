import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelSlopeAtOne

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology

noncomputable section

private theorem spatialAbelParameter_lower {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    v/4≤profileAbelParameter v := by
  have hsq : (sqrt (1-v))^2=1-v := sq_sqrt (sub_nonneg.mpr hv.2.le)
  unfold profileAbelParameter
  nlinarith only [hsq,sq_nonneg (sqrt (1-v)-1)]

theorem spatialAbelSlope_log_bound {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) (half : v≤1/2) :
    ‖profileAbelPhiSlope v‖≤252*(1-log v)^2/sqrt v := by
  let a := profileAbelParameter v
  let F := hypergeometricF a
  let G := hypergeometricF (1-a)
  let D := LegendreForm.parameterFirst a
  let E := LegendreForm.parameterFirst (1-a)
  let H := (F*G)^2
  have ham := spatialAbelParameter_mem hv
  have hAhalf : a<1/2 := ham.2
  have ha : a∈Ioo (0:ℝ) 1 := ⟨ham.1,hAhalf.trans (by norm_num)⟩
  have hFG : 1≤F ∧ 1≤G := spatialNormal_hypergeometric_ge_one ha
  have hFp : 0<F := zero_lt_one.trans_le hFG.1
  have hGp : 0<G := zero_lt_one.trans_le hFG.2
  have hD := LegendreForm.parameter_derivative_bounds (Ioo_subset_Ico_self ha)
  have hE := LegendreForm.parameter_derivative_bounds (Ioo_subset_Ico_self (reflect_mem ha))
  rw [sub_sub_cancel] at hE
  have hD₀ : 0≤D := hD.1
  have hE₀ : 0≤E := hE.1
  have hpi : 1/π≤1 := (div_le_one₀ pi_pos).2 (by linarith only [one_le_pi_div_two])
  have hD₂ : D≤2 := hD.2.1.trans ((div_le_iff₀ (sub_pos.mpr ha.2)).2
    (hpi.trans (by linarith [hAhalf])))
  have hE₄ : E≤4/v := by
    refine hE.2.1.trans ((div_le_div_of_nonneg_right hpi ha.1.le).trans ?_)
    have h := one_div_le_one_div_of_le (div_pos hv.1 (by norm_num : (0:ℝ)<4)) (spatialAbelParameter_lower hv)
    simpa only [one_div,inv_div] using h
  have hvS : 0<sqrt v := sqrt_pos.2 hv.1
  have h1 : 1≤2*sqrt (1-v) := by
    have h := sqrt_le_sqrt (show (1/2:ℝ)^2≤1-v by nlinarith [half])
    rw [sqrt_sq (by norm_num : (0:ℝ)≤1/2)] at h
    linarith
  have hH : 0≤H := sq_nonneg _
  have hFHD : F*D*G^2≤2*H := by
    calc
      _ = (D/F)*H := by dsimp only [H]; field_simp [hFp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_self hD₀ hFG.1).trans hD₂) hH
  have hGHE : F^2*G*E≤(4/v)*H := by
    calc
      _ = (E/G)*H := by dsimp only [H]; field_simp [hGp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_self hE₀ hFG.2).trans hE₄) hH
  have hS : sqrt v≤1/sqrt v := (le_div_iff₀ hvS).2 (by rw [← pow_two,sq_sqrt hv.1.le]; exact hv.2.le)
  let X := F^2*G^2/(2*sqrt v)
  let Y := sqrt v*F*D*G^2/(2*sqrt (1-v))
  let Z := sqrt v*F^2*G*E/(2*sqrt (1-v))
  have hY : Y≤2*H/sqrt v := by
    calc
      _ = sqrt v*(F*D*G^2)/(2*sqrt (1-v)) := by dsimp [Y]; ring
      _ ≤ sqrt v*(F*D*G^2) := div_le_self (by positivity) h1
      _ ≤ sqrt v*(2*H) := mul_le_mul_of_nonneg_left hFHD hvS.le
      _ ≤ (1/sqrt v)*(2*H) := mul_le_mul_of_nonneg_right hS (by positivity)
      _ = _ := by ring
  have hZ : Z≤4*H/sqrt v := by
    calc
      _ = sqrt v*(F^2*G*E)/(2*sqrt (1-v)) := by dsimp [Z]; ring
      _ ≤ sqrt v*(F^2*G*E) := div_le_self (by positivity) h1
      _ ≤ sqrt v*((4/v)*H) := mul_le_mul_of_nonneg_left hGHE hvS.le
      _ = _ := by
        field_simp [hvS.ne',hv.1.ne']
        rw [sq_sqrt hv.1.le]
  have hX : X=H/(2*sqrt v) := by dsimp only [X,H]; ring
  have hHBound : H≤36*(1-log v)^2 := by
    have h := (profileAbelPhi_log_bound hv).2
    change sqrt v*F^2*G^2≤36*sqrt v*(1-log v)^2 at h
    apply le_of_mul_le_mul_left ?_ hvS
    calc
      sqrt v*H = sqrt v*F^2*G^2 := by dsimp only [H]; ring
      _ ≤ 36*sqrt v*(1-log v)^2 := h
      _ = _ := by ring
  change ‖X+Y-Z‖≤_
  have hX₀ : 0≤X := by rw [hX]; positivity
  have hY₀ : 0≤Y := by dsimp only [Y]; positivity
  have hZ₀ : 0≤Z := by dsimp only [Z]; positivity
  have hXYZ := norm_sub_le (X+Y) Z
  rw [Real.norm_of_nonneg (add_nonneg hX₀ hY₀), Real.norm_of_nonneg hZ₀] at hXYZ
  calc
    _ ≤ X+Y+Z := hXYZ
    _ ≤ H/(2*sqrt v)+2*H/sqrt v+4*H/sqrt v := add_le_add (add_le_add hX.le hY) hZ
    _ = (13/2)*H/sqrt v := by ring
    _ ≤ 7*H/sqrt v := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hH) hvS.le
    _ ≤ 7*(36*(1-log v)^2)/sqrt v := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hHBound (by norm_num)) hvS.le
    _ = _ := by ring

end
end PersymmetricExtremals.Chains.SineContinuum
