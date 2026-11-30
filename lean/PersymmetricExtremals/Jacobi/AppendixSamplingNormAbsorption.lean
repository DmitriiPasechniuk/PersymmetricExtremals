import PersymmetricExtremals.Jacobi.AppendixSamplingRegularizedWeight

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory
noncomputable section

/-- Integrating the weighted pointwise estimate absorbs sufficiently short endpoint arcs. -/
theorem appendix_sampling_norm_absorption {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    ∃ η : ℝ, 0<η ∧ η≤1/2 ∧ ∀ m : ℕ, 0<m → ∀ P : ℝ[X], P.natDegree≤m →
      ∀ H : ℝ → ℝ, IntervalIntegrable H volume (-π) π → (∀ t, 0≤H t) →
      ∀ D : ℝ, 0<D →
      (∀ t : ℝ, η/(m:ℝ)≤|t| → |t|≤π-η/(m:ℝ) →
        appendixSamplingSmoothWeight a b m t≤D*H t) →
      (∫ t in (-π)..π, |P.eval (cos t)|^2*appendixSamplingSmoothWeight a b m t)≤
        (2*D)*(∫ t in (-π)..π, |P.eval (cos t)|^2*H t) := by
  obtain ⟨C,hC,hPoint⟩ := appendix_sampling_smooth_weight_pointwise ha hb
  let η := min (1/2:ℝ) (1/(8*C))
  have hη₀ : 0<η := lt_min (by norm_num) (by positivity)
  have hη₁ : η≤1/2 := min_le_left _ _
  have hηC : 4*C*η≤1/2 := by
    calc
      _ ≤ (4*C)*(1/(8*C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := by field_simp [hC.ne']; norm_num
  refine ⟨η,hη₀,hη₁,?_⟩
  intro m hm P hP H hH hH₀ D hD hAway
  let δ := η/(m:ℝ)
  let G (t : ℝ) := |P.eval (cos t)|^2
  let F (t : ℝ) := G t*appendixSamplingSmoothWeight a b m t
  let W (t : ℝ) := G t*H t
  let I := ∫ t in (-π)..π, F t
  let J := ∫ t in (-π)..π, W t
  let A := C*(m:ℝ)*I
  have hM : (0:ℝ)<m := by exact_mod_cast hm
  have hM₁ : (1:ℝ)≤m := by exact_mod_cast hm
  have hδ : 0<δ := div_pos hη₀ hM
  have hδ' : δ≤π/2 := by
    calc
      δ ≤ η := div_le_self hη₀.le hM₁
      _ ≤ 1/2 := hη₁
      _ ≤ _ := by linarith only [pi_gt_three]
  have hG : Continuous G := by dsimp only [G]; fun_prop
  have hF : Continuous F := hG.mul (appendix_sampling_smooth_weight_continuous a b hm)
  have hF₀ (t : ℝ) : 0≤F t := mul_nonneg (sq_nonneg _) (appendix_sampling_smooth_weight_pos a b hm t).le
  have hW₀ (t : ℝ) : 0≤W t := mul_nonneg (sq_nonneg _) (hH₀ t)
  have hW : IntervalIntegrable W volume (-π) π := hH.continuousOn_mul hG.continuousOn
  have hI : 0≤I := intervalIntegral.integral_nonneg (by linarith only [pi_pos]) (fun t _ => hF₀ t)
  have hA : 0≤A := by dsimp only [A]; positivity
  have hCut {u v : ℝ} (hu : -π≤u) (huv : u≤v) (hv : v≤π) : IntervalIntegrable W volume u v := by
    apply hW.mono_set
    have hi : -π≤π := by linarith only [pi_pos]
    rw [uIcc_of_le huv,uIcc_of_le hi]
    exact Icc_subset_Icc hu hv
  have hBad {u v : ℝ} (huv : u≤v) : (∫ t in u..v, F t)≤(v-u)*A := by
    have hJ : (∫ _ in u..v, A)=(v-u)*A := by rw [intervalIntegral.integral_const,smul_eq_mul]
    rw [←hJ]
    apply intervalIntegral.integral_mono_on huv (hF.intervalIntegrable _ _) intervalIntegrable_const
    intro t _
    change G t*appendixSamplingSmoothWeight a b m t≤A
    rw [mul_comm]
    exact hPoint m hm P hP t
  have hGood {u v : ℝ} (hu : -π≤u) (huv : u≤v) (hv : v≤π)
      (hregion : ∀ t∈Icc u v, δ≤|t| ∧ |t|≤π-δ) :
      (∫ t in u..v, F t)≤D*(∫ t in u..v, W t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on huv (hF.intervalIntegrable _ _) ((hCut hu huv hv).const_mul D)
    intro t ht
    exact (mul_le_mul_of_nonneg_left (hAway t (hregion t ht).1 (hregion t ht).2)
      (sq_nonneg _)).trans_eq (by dsimp only [W]; ring)
  have h₀ : -π≤ -π+δ := le_add_of_nonneg_right hδ.le
  have h₁ : -π+δ≤ -δ := by linarith only [hδ']
  have h₂ : -δ≤δ := by linarith only [hδ]
  have h₃ : δ≤π-δ := by linarith only [hδ']
  have h₄ : π-δ≤π := sub_le_self _ hδ.le
  have hB₀ := hBad h₀
  have hB₁ := hBad h₂
  have hB₂ := hBad h₄
  have hG₀ := hGood h₀ h₁ (h₂.trans (h₃.trans h₄)) (fun t ht => by
    rw [abs_of_nonpos (ht.2.trans (neg_nonpos.mpr hδ.le))]
    exact ⟨by linarith only [ht.2],by linarith only [ht.1]⟩)
  have hG₁ := hGood (h₀.trans (h₁.trans h₂)) h₃ h₄ (fun t ht => by
    rw [abs_of_nonneg (hδ.le.trans ht.1)]
    exact ht)
  have hFseg (u v w : ℝ) :
      (∫ t in u..v, F t)+(∫ t in v..w, F t)=∫ t in u..w, F t :=
    intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)
  have hWseg {u v w : ℝ} (hU : -π≤u) (hUV : u≤v) (hVW : v≤w) (hW' : w≤π) :
      (∫ t in u..v, W t)+(∫ t in v..w, W t)=∫ t in u..w, W t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hCut hU hUV (hVW.trans hW')) (hCut (hU.trans hUV) hVW hW')
  have hWF₀ := intervalIntegral.integral_nonneg (μ := volume) h₀ (fun t _ => hW₀ t)
  have hWF₁ := intervalIntegral.integral_nonneg (μ := volume) h₂ (fun t _ => hW₀ t)
  have hWF₂ := intervalIntegral.integral_nonneg (μ := volume) h₄ (fun t _ => hW₀ t)
  have hWGood :
      (∫ t in (-π+δ)..(-δ), W t)+(∫ t in δ..(π-δ), W t)≤J := by
    dsimp only [J]
    linarith only [hWF₀,hWF₁,hWF₂,
      hWseg le_rfl h₀ h₁ (h₂.trans (h₃.trans h₄)),
      hWseg le_rfl (h₀.trans h₁) h₂ (h₃.trans h₄),
      hWseg le_rfl (h₀.trans (h₁.trans h₂)) h₃ h₄,
      hWseg le_rfl (h₀.trans (h₁.trans (h₂.trans h₃))) h₄ le_rfl]
  have hPred : I≤4*δ*A+D*J := by
    have h := mul_le_mul_of_nonneg_left hWGood hD.le
    dsimp only [I]
    nlinarith only [hB₀,hB₁,hB₂,hG₀,hG₁,h,
      hFseg (-π) (-π+δ) (-δ),hFseg (-π) (-δ) δ,
      hFseg (-π) δ (π-δ),hFseg (-π) (π-δ) π]
  have hID : 4*δ*A=(4*C*η)*I := by dsimp only [δ,A]; field_simp [hM.ne']
  rw [hID] at hPred
  have hAbs := mul_le_mul_of_nonneg_right hηC hI
  change I≤(2*D)*J
  nlinarith only [hPred,hAbs]

/-- The interval-average regularization gives an equivalent weighted polynomial norm. -/
theorem appendix_sampling_average_norm_to_raw {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    ∃ C > (0:ℝ), ∀ m : ℕ, 2≤m → ∀ P : ℝ[X], P.natDegree≤m →
      (∫ t in (-π)..π, |P.eval (cos t)|^2*appendixAngularAverage a b m t)≤
        C*(∫ t in (-π)..π, |P.eval (cos t)|^2*appendixAngularWeight a b t) := by
  obtain ⟨η,hη,_,hAbs⟩ := appendix_sampling_norm_absorption ha hb
  obtain ⟨_,C,_,hC,hA⟩ := appendix_sampling_smooth_weight_comparison ha hb
  let D := (1+π/η)^(a+b)
  have hD : 0<D := rpow_pos_of_pos (by positivity) _
  refine ⟨C*(2*D),by positivity,?_⟩
  intro m hm P hP
  let m₀ := zero_lt_two.trans_le hm
  let F (t : ℝ) := |P.eval (cos t)|^2
  let W := appendixAngularWeight a b
  let S := appendixSamplingSmoothWeight a b m
  let A := appendixAngularAverage a b m
  let M := (m:ℝ)
  let R := 1+π/η
  have hM : 0<M := by dsimp only [M]; exact_mod_cast m₀
  have hR : 0<R := by dsimp only [R]; positivity
  have hW := appendix_angular_weight_integrable ((by norm_num : (-1:ℝ)<0).trans_le ha)
    ((by norm_num : (-1:ℝ)<0).trans_le hb) (-π) π
  have hComp (t : ℝ) (hL : η/M≤|t|) (hU : |t|≤π-η/M) : S t≤D*W t := by
    have hηM : 0<η/M := div_pos hη hM
    have ht : |t|≤π := hU.trans (sub_le_self _ hηM.le)
    let u := appendixAngularChord t
    let v := |cos (t/2)|
    have hu₀ : 0≤u := abs_nonneg _
    have hv₀ : 0≤v := abs_nonneg _
    have hu : (η/M)/π≤u := (div_le_div_of_nonneg_right hL pi_pos.le).trans (appendix_abs_le_angular_chord ht)
    have hv : (η/M)/π≤v := by
      have H : η/M≤π-|t| := by linarith only [hU]
      have H₀ : 0≤π-|t| := sub_nonneg.mpr ht
      have H₁ : abs (π-|t|)≤π := by rw [abs_of_nonneg H₀]; exact sub_le_self _ (abs_nonneg _)
      rw [show v=appendixAngularChord (π-|t|) from appendix_cos_half_as_chord ht]
      have H₂ := appendix_abs_le_angular_chord H₁
      rw [abs_of_nonneg H₀] at H₂
      exact (div_le_div_of_nonneg_right H pi_pos.le).trans H₂
    have hSmall {z : ℝ} (hz : (η/M)/π≤z) : z+1/M≤R*z := by
      have hz' : ((η/M)/π)*π≤z*π := mul_le_mul_of_nonneg_right hz pi_pos.le
      rw [div_mul_cancel₀ _ pi_pos.ne'] at hz'
      have hz'' : (1/M)*η≤π*z :=
        (show (1/M)*η=η/M by ring).le.trans (hz'.trans_eq (mul_comm _ _))
      have hh : 1/M≤(π*z)/η := (le_div_iff₀ hη).mpr hz''
      calc
        _ ≤ z+(π*z)/η := add_le_add le_rfl hh
        _ = _ := by dsimp only [R]; ring
    have hU' := rpow_le_rpow (add_nonneg hu₀ (by positivity : 0≤1/M)) (hSmall hu) ha
    have hV' := rpow_le_rpow (add_nonneg hv₀ (by positivity : 0≤1/M)) (hSmall hv) hb
    have hh := mul_le_mul hU' hV' (rpow_nonneg (add_nonneg hv₀ (by positivity : 0≤1/M)) _)
      (rpow_nonneg (mul_nonneg hR.le hu₀) _)
    rw [mul_rpow hR.le hu₀,mul_rpow hR.le hv₀] at hh
    change (u+1/M)^a*(v+1/M)^b≤D*(u^a*v^b)
    exact hh.trans_eq (by dsimp only [D]; rw [show (1+π/η)^(a+b) = R^a*R^b from rpow_add hR a b]; ring)
  have hNorm := hAbs m m₀ P hP W hW (appendix_angular_weight_nonneg a b) D hD hComp
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hS : Continuous S := appendix_sampling_smooth_weight_continuous a b m₀
  have hCont : Continuous A := by
    let V (t : ℝ) := ∫ u in (0:ℝ)..t, W u
    have hV : Continuous V := intervalIntegral.continuous_primitive
      (fun l u => appendix_angular_weight_integrable ((by norm_num : (-1:ℝ)<0).trans_le ha)
        ((by norm_num : (-1:ℝ)<0).trans_le hb) l u) 0
    have hEq : A=fun t => M*(V (t+1/M)-V (t-1/M)) := by
      funext t
      have H := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (appendix_angular_weight_integrable ((by norm_num : (-1:ℝ)<0).trans_le ha)
          ((by norm_num : (-1:ℝ)<0).trans_le hb) 0 (t-1/M))
        (appendix_angular_weight_integrable ((by norm_num : (-1:ℝ)<0).trans_le ha)
          ((by norm_num : (-1:ℝ)<0).trans_le hb) (t-1/M) (t+1/M))
      simp only [V]
      change M*(∫ u in t-1/M..t+1/M, W u)=_
      congr 1
      linarith only [H]
    rw [hEq]
    exact continuous_const.mul ((hV.comp (continuous_id.add continuous_const)).sub
      (hV.comp (continuous_id.sub continuous_const)))
  change (∫ t in (-π)..π, F t*A t)≤C*(2*D)*(∫ t in (-π)..π, F t*W t)
  calc
    _ ≤ C*(∫ t in (-π)..π, F t*S t) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by linarith only [pi_pos])
        ((hF.mul hCont).intervalIntegrable _ _)
        ((hF.mul hS).intervalIntegrable (-π) π |>.const_mul C)
      intro t ht
      change F t*A t≤C*(F t*S t)
      exact (mul_le_mul_of_nonneg_left (hA m hm t (abs_le.mpr ht)).2
        (show 0≤F t from sq_nonneg _)).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hNorm hC.le).trans_eq (by ring)

end
end PersymmetricExtremals
