import PersymmetricExtremals.Jacobi.AppendixSamplingKernelIntegral

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory
noncomputable section

/-- The angular weight regularized separately at the two endpoints. -/
def appendixSamplingSmoothWeight (a b : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (appendixAngularChord t+1/(m:ℝ))^a*(|cos (t/2)|+1/(m:ℝ))^b

theorem appendix_sampling_smooth_weight_continuous (a b : ℝ) {m : ℕ} (hm : 0<m) :
    Continuous (appendixSamplingSmoothWeight a b m) := by
  have hM : (0:ℝ)<m := by exact_mod_cast hm
  unfold appendixSamplingSmoothWeight appendixAngularChord
  apply Continuous.mul
  · apply ((continuous_sin.comp (continuous_id.div_const 2)).abs.add continuous_const).rpow_const
    intro x
    left
    exact (add_pos_of_nonneg_of_pos (abs_nonneg _) (one_div_pos.mpr hM)).ne'
  · apply ((continuous_cos.comp (continuous_id.div_const 2)).abs.add continuous_const).rpow_const
    intro x
    left
    exact (add_pos_of_nonneg_of_pos (abs_nonneg _) (one_div_pos.mpr hM)).ne'

theorem appendix_sampling_smooth_weight_pos (a b : ℝ) {m : ℕ} (hm : 0<m) (t : ℝ) :
    0<appendixSamplingSmoothWeight a b m t := by
  have hM : (0:ℝ)<m := by exact_mod_cast hm
  unfold appendixSamplingSmoothWeight appendixAngularChord
  positivity

theorem appendix_cos_half_as_chord {t : ℝ} (_ht : |t|≤π) :
    |cos (t/2)|=appendixAngularChord (π-|t|) := by
  have h : cos (t/2)=cos (|t|/2) := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,neg_div,cos_neg]
  unfold appendixAngularChord
  rw [sub_div,sin_pi_div_two_sub,h]

/-- The smoothed half-angle densities and the window averages have identical uniform scales. -/
theorem appendix_sampling_smooth_weight_comparison {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ m : ℕ, 2≤m → ∀ t : ℝ, |t|≤π →
      c*appendixSamplingSmoothWeight a b m t≤appendixAngularAverage a b m t ∧
      appendixAngularAverage a b m t≤C*appendixSamplingSmoothWeight a b m t := by
  obtain ⟨c,C,hc,hC,hAvg⟩ := appendix_jacobi_weight_average
    ((by norm_num : (-1:ℝ)<0).trans_le ha) ((by norm_num : (-1:ℝ)<0).trans_le hb)
  let D := π^(a+b)
  have hD : 0<D := rpow_pos_of_pos pi_pos _
  refine ⟨c,C*D,hc,mul_pos hC hD,?_⟩
  intro m hm t ht
  let δ := 1/(m:ℝ)
  let v := π-|t|
  let u := |t|
  let s := appendixAngularChord t
  let w := |cos (t/2)|
  have hM : (0:ℝ)<m := by exact_mod_cast zero_lt_two.trans_le hm
  have hδ : 0<δ := by dsimp only [δ]; positivity
  have hπ : 1≤π := by linarith only [pi_gt_three]
  have hu : 0≤u := abs_nonneg _
  have hv : 0≤v := sub_nonneg.mpr ht
  have hvπ : |v|≤π := by rw [abs_of_nonneg hv]; exact sub_le_self _ hu
  have hs₁ : s≤u := (appendix_angular_chord_le_abs t).trans (by dsimp only [u]; linarith only [hu])
  have hw₁ : w≤v := by
    rw [show w=appendixAngularChord v from appendix_cos_half_as_chord ht]
    have H := appendix_angular_chord_le_abs v
    rw [abs_of_nonneg hv] at H
    linarith only [H,hv]
  have hs₂ : u≤π*s := by
    refine ((div_le_iff₀ pi_pos).mp (appendix_abs_le_angular_chord ht)).trans_eq (mul_comm _ _)
  have hw₂ : v≤π*w := by
    have H := appendix_abs_le_angular_chord hvπ
    rw [abs_of_nonneg hv,←appendix_cos_half_as_chord ht] at H
    exact ((div_le_iff₀ pi_pos).mp H).trans_eq (mul_comm _ _)
  have hδ' : δ≤π*δ := le_mul_of_one_le_left hδ.le hπ
  have hs₀ : 0≤s := abs_nonneg _
  have hw₀ : 0≤w := abs_nonneg _
  have h₀ : (s+δ)^a*(w+δ)^b≤(u+δ)^a*(v+δ)^b :=
    mul_le_mul (rpow_le_rpow (add_nonneg hs₀ hδ.le) (add_le_add hs₁ le_rfl) ha)
      (rpow_le_rpow (add_nonneg hw₀ hδ.le) (add_le_add hw₁ le_rfl) hb)
      (rpow_nonneg (add_nonneg hw₀ hδ.le) _) (rpow_nonneg (add_nonneg hu hδ.le) _)
  have h₁ : (u+δ)^a*(v+δ)^b≤D*((s+δ)^a*(w+δ)^b) := by
    have H₀ : u+δ≤π*(s+δ) := by nlinarith only [hs₂,hδ']
    have H₁ : v+δ≤π*(w+δ) := by nlinarith only [hw₂,hδ']
    have H := mul_le_mul (rpow_le_rpow (add_nonneg hu hδ.le) H₀ ha)
      (rpow_le_rpow (add_nonneg hv hδ.le) H₁ hb) (rpow_nonneg (add_nonneg hv hδ.le) _)
      (rpow_nonneg (mul_nonneg pi_pos.le (add_nonneg hs₀ hδ.le)) _)
    rw [mul_rpow pi_pos.le (add_nonneg hs₀ hδ.le),mul_rpow pi_pos.le (add_nonneg hw₀ hδ.le)] at H
    rw [show D=π^a*π^b from rpow_add pi_pos a b]
    exact H.trans_eq (by ring)
  obtain ⟨hL,hU⟩ := hAvg m hm t ht
  change c*((s+δ)^a*(w+δ)^b)≤appendixAngularAverage a b m t ∧
    appendixAngularAverage a b m t≤(C*D)*((s+δ)^a*(w+δ)^b)
  constructor
  · exact (mul_le_mul_of_nonneg_left h₀ hc.le).trans hL
  · exact (hU.trans (mul_le_mul_of_nonneg_left h₁ hC.le)).trans_eq (by ring)

private theorem appendix_abs_cos_half_triangle (t s : ℝ) :
    |cos (t/2)|≤|cos (s/2)|+appendixAngularChord (t-s) := by
  unfold appendixAngularChord
  rw [show t/2=s/2+(t-s)/2 by ring,cos_add]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add
    (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))

/-- The regularized weight at one angle is controlled by the weight at a nearby angle. -/
theorem appendix_sampling_smooth_weight_variation {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    {m : ℕ} (hm : 0<m) (t s : ℝ) :
    appendixSamplingSmoothWeight a b m t≤
      (1+(m:ℝ)*appendixAngularChord (t-s))^(a+b)*appendixSamplingSmoothWeight a b m s := by
  let M := (m:ℝ)
  let D := appendixAngularChord (t-s)
  let δ := 1/M
  let K := 1+M*D
  have hM : 0<M := by dsimp only [M]; exact_mod_cast hm
  have hδ : 0<δ := by dsimp only [δ]; positivity
  have hD : 0≤D := abs_nonneg _
  have hK : 0<K := by dsimp only [K]; positivity
  have hOne (x y : ℝ) (hy : 0≤y) (h : x≤y+D) : x+δ≤K*(y+δ) := by
    have hId : K*(y+δ)=y+δ+D+(M*D)*y := by
      dsimp only [K,δ]
      field_simp [hM.ne']
      ring
    rw [hId]
    nlinarith only [h,mul_nonneg (mul_nonneg hM.le hD) hy]
  have hu : appendixAngularChord t≤appendixAngularChord s+D := by
    have H := appendix_angular_chord_add s (t-s)
    rwa [show s+(t-s)=t by ring] at H
  have hv : |cos (t/2)|≤|cos (s/2)|+D := appendix_abs_cos_half_triangle t s
  have hu' := rpow_le_rpow (show 0≤appendixAngularChord t+δ from add_nonneg (abs_nonneg _) hδ.le)
    (hOne (appendixAngularChord t) (appendixAngularChord s) (abs_nonneg _) hu) ha
  have hv' := rpow_le_rpow (by positivity) (hOne _ _ (abs_nonneg _) hv) hb
  have H := mul_le_mul hu' hv' (rpow_nonneg (add_nonneg (abs_nonneg _) hδ.le) _)
    (rpow_nonneg (mul_nonneg hK.le (add_nonneg (show 0≤appendixAngularChord s from abs_nonneg _) hδ.le)) _)
  rw [mul_rpow hK.le (show 0≤appendixAngularChord s+δ from add_nonneg (abs_nonneg _) hδ.le),
    mul_rpow hK.le (show 0≤|cos (s/2)|+δ from add_nonneg (abs_nonneg _) hδ.le)] at H
  change (appendixAngularChord t+δ)^a*(|cos (t/2)|+δ)^b≤
    K^(a+b)*((appendixAngularChord s+δ)^a*(|cos (s/2)|+δ)^b)
  rw [rpow_add hK]
  exact H.trans_eq (by ring)

/-- A local weighted supremum estimate with the exact smoothing scale. -/
theorem appendix_sampling_smooth_weight_pointwise {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    ∃ C > (0:ℝ), ∀ m : ℕ, 0<m → ∀ P : ℝ[X], P.natDegree≤m → ∀ t : ℝ,
      appendixSamplingSmoothWeight a b m t*|P.eval (cos t)|^2≤
        C*(m:ℝ)*(∫ s in (-π)..π, |P.eval (cos s)|^2*appendixSamplingSmoothWeight a b m s) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max 1 (a+b))
  have hr₀ : 1≤r := by
    have h : (1:ℝ)≤r := (le_max_left _ _).trans hr.le
    exact_mod_cast h
  have hr₁ : a+b≤((2*r:ℕ):ℝ) := by
    push_cast
    have H := (le_max_right (1:ℝ) (a+b)).trans hr.le
    have H' : 0< (r:ℝ) := zero_lt_one.trans ((le_max_left (1:ℝ) (a+b)).trans_lt hr)
    linarith only [H,H']
  obtain ⟨C,hC,hRepro⟩ := appendix_sampling_reproducing_square r hr₀
  refine ⟨C,hC,?_⟩
  intro m hm P hP t
  let A := appendixSamplingSmoothWeight a b m
  let W := appendixSamplingEnvelope m r
  let F (s : ℝ) := |P.eval (cos s)|^2
  have hA : Continuous A := appendix_sampling_smooth_weight_continuous a b hm
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hW : Continuous (fun s => W (t-s)) :=
    (appendix_sampling_envelope_continuous m r).comp (continuous_const.sub continuous_id)
  have h₀ (s : ℝ) : A t*W (t-s)≤(m:ℝ)*A s := by
    let K := 1+(m:ℝ)*appendixAngularChord (t-s)
    have hK : 1≤K := by dsimp only [K,appendixAngularChord]; exact le_add_of_nonneg_right (by positivity)
    have hK' : 0<K := zero_lt_one.trans_le hK
    have H := (appendix_sampling_smooth_weight_variation ha hb hm t s).trans
      (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hK hr₁)
        (appendix_sampling_smooth_weight_pos a b hm s).le)
    change A t≤K^(((2*r:ℕ):ℝ))*A s at H
    rw [rpow_natCast] at H
    change A t*((m:ℝ)/(K^(2*r)))≤(m:ℝ)*A s
    have hDen : 0<K^(2*r) := by positivity
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hDen).mpr ((mul_le_mul_of_nonneg_right H (Nat.cast_nonneg _)).trans_eq (by ring))
  change A t*F t≤C*(m:ℝ)*(∫ s in (-π)..π, F s*A s)
  calc
    _ ≤ A t*(C*(∫ s in (-π)..π, F s*W (t-s))) :=
      mul_le_mul_of_nonneg_left (hRepro m hm P hP t) (appendix_sampling_smooth_weight_pos a b hm t).le
    _ = C*(∫ s in (-π)..π, A t*(F s*W (t-s))) := by rw [intervalIntegral.integral_const_mul]; ring
    _ ≤ C*(∫ s in (-π)..π, (m:ℝ)*(F s*A s)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply intervalIntegral.integral_mono_on (by linarith only [pi_pos])
        ((continuous_const.mul (hF.mul hW)).intervalIntegrable _ _)
        ((continuous_const.mul (hF.mul hA)).intervalIntegrable _ _)
      intro s _
      have h := mul_le_mul_of_nonneg_left (h₀ s) (show 0≤F s from sq_nonneg _)
      change A t*(F s*W (t-s))≤(m:ℝ)*(F s*A s)
      convert h using 1 <;> ring
    _ = _ := by rw [intervalIntegral.integral_const_mul,mul_assoc]

end
end PersymmetricExtremals
