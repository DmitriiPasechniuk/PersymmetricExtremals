import PersymmetricExtremals.Chains.SineContinuum.AxisCoordinateCorner
import PersymmetricExtremals.Chains.SineContinuum.HypergeometricEndpoint
import PersymmetricExtremals.Chains.SineContinuum.LegendreFormParameter

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set

noncomputable section

private theorem axisRegular_parameter_bound {p : ℝ} (hp : 0≤p) (hP : p≤1/2) :
    |hypergeometricF p-1|≤(2/π)*p := by
  have hpe : p<1 := by linarith
  have hs : 0<1-p := by linarith
  have hLog : 0≤-log (1-p) := by
    linarith only [log_nonpos hs.le (by linarith)]
  obtain ⟨hLo,hHi⟩ := LegendreForm.parameter_value_bounds ⟨hp,hpe⟩
  have hF : 1≤hypergeometricF p := by linarith only [hLo,hLog]
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv] at hl
  have he : (1-p)⁻¹-1=p/(1-p) := by field_simp [hs.ne']; ring
  rw [he] at hl
  have hL : -log (1-p)≤2*p := hl.trans ((div_le_iff₀ hs).2 (by
    have h := mul_nonneg hp (show 0≤1-2*p by linarith)
    nlinarith only [h]))
  rw [abs_of_nonneg (sub_nonneg.mpr hF)]
  calc
    _ ≤ (1/π)*(-log (1-p)) := by linarith only [hHi]
    _ ≤ (1/π)*(2*p) := mul_le_mul_of_nonneg_left hL (by positivity)
    _ = _ := by ring

/-- The regular imaginary-axis mode has the stated relative error of order `u²`. -/
theorem axisPsiOne_corner :
    ∃ C>0, ∀ u∈Ioc (0:ℝ) 1, |axisPsiOne u/sqrt u-1|≤C*u^2 := by
  refine ⟨1/4+(2/π)/4,by positivity,?_⟩
  intro u hu
  let a := axisAmplitude u/sqrt u
  let p := axisLambda u
  have hP : p≤u^2/4 := (axisLambda_corner hu.1.le).2
  have hp : 0≤p := (axisLambda_mem hu.1).1.le
  have hP₁ : p≤1/2 := by
    have h : u^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ hu.1.le hu.2 2
    linarith only [hP,h]
  obtain ⟨ha₀,ha₁,ha⟩ := axisAmplitude_corner hu.1
  have hFe := (axisRegular_parameter_bound hp hP₁).trans
    (mul_le_mul_of_nonneg_left hP (by positivity : 0≤2/π))
  have he : axisPsiOne u/sqrt u=a*hypergeometricF p := by
    change (axisAmplitude u*hypergeometricF p)/sqrt u=_
    unfold a
    ring
  rw [he,show a*hypergeometricF p-1 = a*(hypergeometricF p-1)+(a-1) by ring]
  calc
    _ ≤ |a*(hypergeometricF p-1)|+|a-1| := abs_add_le _ _
    _ ≤ ((2/π)*(u^2/4))+u^2/4 := by
      rw [abs_mul,abs_of_nonneg ha₀]
      exact add_le_add ((mul_le_mul_of_nonneg_right ha₁ (abs_nonneg _)).trans (by simpa using hFe)) ha
    _ = _ := by ring

private theorem axisLambda_log_difference {u : ℝ} (hu : 0<u) (hu₁ : u≤1) :
    |log (16/axisLambda u)-log (64/u^2)|≤u^2 := by
  let p := axisLambda u
  let q := 4*p/u^2
  have hp : 0<p := (axisLambda_mem hu).1
  have hq : 0<q := by unfold q; positivity
  have hq₁ : q≤1 := (div_le_one (sq_pos_of_pos hu)).2 (by
    linarith only [(axisLambda_corner hu.le).2])
  have hqh : 1/2≤q := (le_div_iff₀ (sq_pos_of_pos hu)).2 (by
    linarith only [axisLambda_corner_lower hu.le hu₁])
  have hErr : 1-q≤u^2/2 := by
    have hl := neg_le_of_abs_le (axisLambda_corner hu.le).1
    have h := (le_div_iff₀ (sq_pos_of_pos hu)).2 (show (1-u^2/2)*u^2≤4*p by
      nlinarith only [hl])
    linarith only [h]
  have hL : log (16/p)-log (64/u^2)= -log q := by
    rw [← log_div (by positivity) (by positivity),← log_inv]
    congr 1
    unfold q
    field_simp [hp.ne',hu.ne']
    norm_num
  have hLn := log_nonpos hq.le hq₁
  rw [hL,abs_of_nonneg (neg_nonneg.mpr hLn)]
  have h := log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [log_inv,show q⁻¹-1=(1-q)/q by field_simp [hq.ne'] ] at h
  calc
    _ ≤ (1-q)/q := h
    _ ≤ (u^2/2)/(1/2) := div_le_div₀ (by positivity) hErr (by norm_num) hqh
    _ = _ := by ring

/-- The logarithmic imaginary-axis mode retains the constant `64` and the
  printed relative remainder `O(u² |log u|)`. -/
theorem axisPsiTwo_corner :
    ∃ δ>0, ∃ C>0, ∀ u∈Ioo (0:ℝ) δ,
      |axisPsiTwo u/sqrt u-(1/π)*log (64/u^2)|≤C*u^2*|log u| := by
  obtain ⟨δ₀,hδ₀,A,hA,hF⟩ := hypergeometricF_endpoint_log
  let δ := min δ₀ (min 1 (exp (-1:ℝ)))
  let B := log 8+2
  let D := log 64+2
  let C := A*(B/4)+1/π+D/(4*π)
  have hB : 0<B := by unfold B; positivity
  have hD : 0<D := by unfold D; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨δ,lt_min hδ₀ (lt_min zero_lt_one (exp_pos _)),C,hC,?_⟩
  intro u hu
  have hu₁ : u≤1 := hu.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huSq : 0<u^2 := sq_pos_of_pos hu.1
  have hlog₁ : log u≤ -1 := by
    have hx : u≤exp (-1:ℝ) := hu.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [log_exp] using log_le_log hu.1 hx
  have hlu : 1≤|log u| := by rw [abs_of_nonpos (by linarith : log u≤0)]; linarith
  let p := axisLambda u
  let a := axisAmplitude u/sqrt u
  let R := log (64/u^2)
  have hp := axisLambda_mem hu.1
  have hPu : p≤u^2/4 := (axisLambda_corner hu.1.le).2
  have hPn : p≤u := by
    have hq := mul_le_mul_of_nonneg_left hu₁ hu.1.le
    nlinarith only [hPu,hq,hu.1]
  have hPd : p<δ₀ := hPn.trans_lt (hu.2.trans_le (min_le_left _ _))
  have hLogp : |log p|≤B*|log u| := by
    rw [abs_of_nonpos (log_nonpos hp.1.le hp.2.le)]
    have hL := log_le_log (div_pos huSq (by norm_num : (0:ℝ)<8)) (axisLambda_corner_lower hu.1.le hu₁)
    rw [log_div huSq.ne' (by norm_num),log_pow] at hL
    norm_num at hL
    unfold B
    have h₈ : 0≤log (8:ℝ) := log_nonneg (by norm_num)
    rw [abs_of_nonpos (by linarith : log u≤0)] at hlu ⊢
    nlinarith only [hL,mul_le_mul_of_nonneg_left hlu h₈]
  have hR : |R|≤D*|log u| := by
    have hR₀ : 0≤R := log_nonneg ((le_div_iff₀ huSq).2 (by
      have h : u^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ hu.1.le hu₁ 2
      linarith only [h]))
    rw [abs_of_nonneg hR₀,show R=log 64-2*log u by
      unfold R
      rw [log_div (by norm_num) huSq.ne',log_pow]
      norm_num]
    unfold D
    have h₆₄ : 0≤log (64:ℝ) := log_nonneg (by norm_num)
    rw [abs_of_nonpos (by linarith : log u≤0)] at hlu ⊢
    nlinarith only [mul_le_mul_of_nonneg_left hlu h₆₄]
  have hReg :
      |hypergeometricF (1-p)-(1/π)*R|≤(A*(B/4)+1/π)*u^2*|log u| := by
    have hErr := hF p ⟨hp.1,hPd⟩
    have hLog := axisLambda_log_difference hu.1 hu₁
    calc
      _ ≤ |hypergeometricF (1-p)-(1/π)*log (16/p)|+
          |(1/π)*(log (16/p)-R)| := by
        have he : hypergeometricF (1-p)-(1/π)*R=
            (hypergeometricF (1-p)-(1/π)*log (16/p))+(1/π)*(log (16/p)-R) := by ring
        rw [he]
        exact abs_add_le _ _
      _ ≤ A*p*|log p|+(1/π)*u^2 := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤1/π)]
        exact add_le_add hErr (mul_le_mul_of_nonneg_left hLog (by positivity))
      _ ≤ A*(u^2/4)*(B*|log u|)+((1/π)*u^2)*|log u| := by
        apply add_le_add
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hPu hA) hLogp (abs_nonneg _) (by positivity)
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left hlu (by positivity : 0≤(1/π)*u^2)
      _ = _ := by ring
  obtain ⟨ha₀,ha₁,ha⟩ := axisAmplitude_corner hu.1
  have he : axisPsiTwo u/sqrt u=a*hypergeometricF (1-p) := by
    change (axisAmplitude u*hypergeometricF (1-p))/sqrt u=_
    unfold a
    ring
  rw [he,show a*hypergeometricF (1-p)-(1/π)*R=
    a*(hypergeometricF (1-p)-(1/π)*R)+(a-1)*((1/π)*R) by ring]
  calc
    _ ≤ |a*(hypergeometricF (1-p)-(1/π)*R)|+|(a-1)*((1/π)*R)| := abs_add_le _ _
    _ ≤ (A*(B/4)+1/π)*u^2*|log u|+(u^2/4)*((1/π)*(D*|log u|)) := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg ha₀,abs_of_nonneg (show (0:ℝ)≤1/π by positivity)]
      exact add_le_add ((mul_le_mul_of_nonneg_right ha₁ (abs_nonneg _)).trans (by simpa using hReg))
        (mul_le_mul ha (mul_le_mul_of_nonneg_left hR (by positivity)) (by positivity) (by positivity))
    _ = _ := by unfold C; ring

end
end PersymmetricExtremals.Chains.SineContinuum
