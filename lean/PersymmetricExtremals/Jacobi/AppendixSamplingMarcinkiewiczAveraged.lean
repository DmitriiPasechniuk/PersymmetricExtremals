import PersymmetricExtremals.Jacobi.AppendixSamplingKernelIntegral

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory
noncomputable section

private theorem sampling_envelope_local_comparison (m r : ℕ) {t θ u : ℝ}
    (hNear : |θ-u|≤1/(8*(m:ℝ))) (hm : 0<m) :
    appendixSamplingEnvelope m r (t-θ)≤(2:ℝ)^(2*r)*appendixSamplingEnvelope m r (t-u) := by
  let M := (m:ℝ)
  have hM : 0<M := by dsimp only [M]; exact_mod_cast hm
  have hD : appendixAngularChord (t-u)≤appendixAngularChord (t-θ)+appendixAngularChord (θ-u) := by
    rw [← show (t-θ)+(θ-u)=t-u by ring]
    exact appendix_angular_chord_add _ _
  have hSmall : M*appendixAngularChord (θ-u)≤1 := by
    have H := ((appendix_angular_chord_le_abs (θ-u)).trans (div_le_div_of_nonneg_right hNear
      (by norm_num : (0:ℝ)≤2)))
    refine (mul_le_mul_of_nonneg_left H hM.le).trans ?_
    norm_num
    field_simp [hM.ne']
    change M≤M*8*2
    nlinarith only [hM]
  have h₀ : 0≤appendixAngularChord (t-θ) := abs_nonneg _
  have hRatio : 1+M*appendixAngularChord (t-u)≤2*(1+M*appendixAngularChord (t-θ)) := by
    have H := mul_le_mul_of_nonneg_left hD hM.le
    nlinarith only [H,hSmall,mul_nonneg hM.le h₀]
  have hDen : 0<(1+M*appendixAngularChord (t-θ))^(2*r) :=
    pow_pos (by dsimp only [appendixAngularChord]; positivity) _
  have hDen' : 0<(1+M*appendixAngularChord (t-u))^(2*r) :=
    pow_pos (by dsimp only [appendixAngularChord]; positivity) _
  have h := pow_le_pow_left₀ (by dsimp only [appendixAngularChord]; positivity) hRatio (2*r)
  rw [mul_pow] at h
  change M/((1+M*appendixAngularChord (t-θ))^(2*r))≤
    (2:ℝ)^(2*r)*(M/((1+M*appendixAngularChord (t-u))^(2*r)))
  rw [←mul_div_assoc]
  exact (div_le_div_iff₀ hDen hDen').mpr (by
    have H := mul_le_mul_of_nonneg_left h hM.le
    exact (H.trans_eq (by ring)).trans_eq' (by ring))

/-- Weighted sampling against the averaged density on separated angles. -/
theorem appendix_sampling_marcinkiewicz_averaged {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ C > (0:ℝ), ∀ m : ℕ, 0<m → ∀ {N : ℕ}, ∀ θ : Fin N → ℝ,
      (∀ i, θ i∈Icc 0 π) → (∀ i j, i≠j → 1/(2*(m:ℝ))≤|θ i-θ j|) →
      ∀ P : ℝ[X], P.natDegree≤m →
      (∑ i : Fin N, (1/(m:ℝ))*appendixAngularAverage a b m (θ i)*|P.eval (cos (θ i))|^2)≤
        C*(∫ u in (-π)..π, |P.eval (cos u)|^2*appendixAngularAverage a b m u) := by
  obtain ⟨D,hD,hDouble⟩ := jacobi_weight_doubling ha hb
  obtain ⟨r,hr⟩ := exists_nat_gt (max 1 (2*D))
  have hr' : (1:ℝ)<r := (le_max_left _ _).trans_lt hr
  have hr₁ : 1≤r := by exact_mod_cast hr'.le
  have hPow : D/(2:ℝ)^(2*r)≤1/2 := by
    have H : (r:ℝ)<(2:ℝ)^r := by exact_mod_cast (show r<2^r from Nat.lt_two_pow_self)
    have H' : (2:ℝ)^r≤(2:ℝ)^(2*r) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hD' := (le_max_right (1:ℝ) (2*D)).trans_lt hr
    exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^(2*r))).mpr (by linarith only [H,H',hD'])
  obtain ⟨K,hK,hRepro⟩ := appendix_sampling_reproducing_square r hr₁
  let C := K*(D^3*(2:ℝ)^(2*r)*(2*π^(2*r)*D))
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro m hm N θ hθ hsep P hP
  classical
  let M := (m:ℝ)
  let δ := 1/(8*M)
  let A := appendixAngularAverage a b m
  let U := appendixAngularWeight a b
  let W := appendixSamplingEnvelope m r
  let A₀ := D^3*(2:ℝ)^(2*r)
  let A₁ := 2*π^(2*r)*D
  let J := Ioc (-π/2) (3*π/2)
  let S (i : Fin N) := Ioc (θ i-δ) (θ i+δ)
  have hM : 0<M := by dsimp only [M]; exact_mod_cast hm
  have hM₁ : 1≤M := by dsimp only [M]; exact_mod_cast hm
  have hδ : 0<δ := by dsimp only [δ]; positivity
  have hδπ : δ≤π/2 := by
    calc
      δ ≤ 1/8 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hM₁])
      _ ≤ _ := by linarith only [pi_gt_three]
  have hSep : 2*δ<1/(2*M) := by
    rw [show 2*δ=1/(4*M) by dsimp only [δ]; ring]
    exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by nlinarith only [hM])
  have hSub (i : Fin N) : S i⊆J := by
    apply Ioc_subset_Ioc
    · linarith only [hδπ,(hθ i).1]
    · linarith only [hδπ,(hθ i).2]
  have hDis : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hxi' : x∈Ioc (θ i-δ) (θ i+δ) := hxi
    have hxj' : x∈Ioc (θ j-δ) (θ j+δ) := hxj
    have H := hsep i j hij
    have hAbs : |θ i-θ j|≤2*δ := abs_le.mpr ⟨
      by linarith only [hxi'.2,hxj'.1], by linarith only [hxi'.1,hxj'.2]⟩
    exact (not_lt_of_ge (H.trans hAbs)) hSep
  have hA (t : ℝ) : 0≤A t := by
    unfold A appendixAngularAverage
    exact mul_nonneg hM.le (intervalIntegral.integral_nonneg
      (by
        have h : 0≤1/(m:ℝ) := by positivity
        linarith only [h])
      (fun u _ => appendix_angular_weight_nonneg a b u))
  have hSmall (i : Fin N) :
      (1/M)*A (θ i)≤D^3*(∫ u in S i, U u) := by
    have H := appendix_angular_window_dyadic hD hDouble (θ i) hδ 3
    have hScale : (2:ℝ)^3*δ=1/M := by dsimp only [δ]; ring
    rw [hScale] at H
    rw [←intervalIntegral.integral_of_le (by linarith only [hδ] : θ i-δ≤θ i+δ)]
    refine H.trans_eq' ?_
    change (∫ u in θ i-1/M..θ i+1/M, U u)=(1/M)*(M*(∫ u in θ i-1/M..θ i+1/M, U u))
    rw [←mul_assoc,one_div,inv_mul_cancel₀ hM.ne',one_mul]
  have hKFun (u : ℝ) : Continuous (fun t => W (u-t)) :=
    (appendix_sampling_envelope_continuous m r).comp (continuous_const.sub continuous_id)
  have hMass (u : ℝ) :
      (∑ i : Fin N, ((1/M)*A (θ i))*W (u-θ i))≤(A₀*A₁)*A u := by
    let V (t : ℝ) := U t*W (u-t)
    have hV : IntervalIntegrable V volume (-π/2) (3*π/2) :=
      (appendix_angular_weight_integrable ha hb _ _).mul_continuousOn (hKFun u).continuousOn
    have hJ : -π/2≤3*π/2 := by linarith only [pi_pos]
    have hVJ : IntegrableOn V J := hV.1
    have hVPos (t : ℝ) : 0≤V t :=
      mul_nonneg (appendix_angular_weight_nonneg a b t) (appendix_sampling_envelope_pos hm r _).le
    have hOne (i : Fin N) :
        ((1/M)*A (θ i))*W (u-θ i)≤A₀*(∫ t in S i, V t) := by
      have hI : θ i-δ≤θ i+δ := by linarith only [hδ]
      have hU : IntervalIntegrable U volume (θ i-δ) (θ i+δ) := appendix_angular_weight_integrable ha hb _ _
      have hW : 0≤W (u-θ i) := (appendix_sampling_envelope_pos hm r _).le
      have h₀ := mul_le_mul_of_nonneg_right (hSmall i) hW
      have h₁ : (∫ t in S i, U t)*W (u-θ i)≤(2:ℝ)^(2*r)*(∫ t in S i, V t) := by
        simp only [S,←intervalIntegral.integral_of_le hI]
        rw [←intervalIntegral.integral_mul_const,←intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on hI (hU.mul_const _) ((hU.mul_continuousOn (hKFun u).continuousOn).const_mul _)
        intro t ht
        have ht' : |θ i-t|≤δ := abs_le.mpr ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
        exact (mul_le_mul_of_nonneg_left (sampling_envelope_local_comparison m r ht' hm)
          (appendix_angular_weight_nonneg a b t)).trans_eq (by ring)
      have h₂ := mul_le_mul_of_nonneg_left h₁ (pow_nonneg hD.le 3)
      exact h₀.trans ((h₂.trans_eq (by dsimp only [A₀]; ring)).trans_eq' (by ring))
    calc
      _ ≤ ∑ i, A₀*(∫ t in S i, V t) := Finset.sum_le_sum (fun i _ => hOne i)
      _ = A₀*(∫ t in ⋃ i : Fin N, S i, V t) := by
        rw [←Finset.mul_sum,integral_iUnion_fintype (fun i => measurableSet_Ioc) hDis
          (fun i => hVJ.mono_set (hSub i))]
      _ ≤ A₀*(∫ t in J, V t) := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hVJ (Filter.Eventually.of_forall hVPos) (iUnion_subset hSub).eventuallySubset)
        (by dsimp only [A₀]; positivity)
      _ ≤ _ := by
        rw [show (A₀*A₁)*A u=A₀*(A₁*A u) by ring]
        apply mul_le_mul_of_nonneg_left _ (by dsimp only [A₀]; positivity)
        unfold J
        rw [←intervalIntegral.integral_of_le hJ,show 3*π/2= -π/2+2*π by ring]
        exact appendix_sampling_envelope_weighted_integral ha hb m r hm hD hDouble hPow u (-π/2)
  have hWrev (u v : ℝ) : W (u-v)=W (v-u) := by
    rw [←show -(u-v)=v-u by ring]
    exact ((appendix_sampling_envelope_even m r) (u-v)).symm
  have hPcont : Continuous (fun u => |P.eval (cos u)|^2) := by fun_prop
  have hI (i : Fin N) : IntervalIntegrable (fun u => ((1/M)*A (θ i))*(|P.eval (cos u)|^2*W (θ i-u)))
      volume (-π) π :=
    ((hPcont.mul (hKFun (θ i))).intervalIntegrable _ _).const_mul _
  have hAInt : IntervalIntegrable A volume (-π) π := by
    let V (t : ℝ) := ∫ u in (0:ℝ)..t, U u
    have hV : Continuous V := intervalIntegral.continuous_primitive
      (fun l u => appendix_angular_weight_integrable ha hb l u) 0
    have hEq : A=fun t => M*(V (t+1/M)-V (t-1/M)) := by
      funext t
      have H := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (appendix_angular_weight_integrable ha hb 0 (t-1/M))
        (appendix_angular_weight_integrable ha hb (t-1/M) (t+1/M))
      simp only [V]
      change M*(∫ u in t-1/M..t+1/M, U u)=_
      congr 1
      linarith only [H]
    rw [hEq]
    exact (continuous_const.mul ((hV.comp (continuous_id.add continuous_const)).sub
      (hV.comp (continuous_id.sub continuous_const)))).intervalIntegrable _ _
  change (∑ i : Fin N, (1/M)*A (θ i)*|P.eval (cos (θ i))|^2)≤C*_
  calc
    _ ≤ ∑ i : Fin N, ((1/M)*A (θ i))*(K*(∫ u in (-π)..π, |P.eval (cos u)|^2*W (θ i-u))) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hRepro m hm P hP (θ i))
        (mul_nonneg (by positivity) (hA (θ i))))
    _ = K*(∫ u in (-π)..π, ∑ i : Fin N, ((1/M)*A (θ i))*(|P.eval (cos u)|^2*W (θ i-u))) := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => hI i),Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul]
      ring
    _ ≤ K*(∫ u in (-π)..π, |P.eval (cos u)|^2*((A₀*A₁)*A u)) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      have hInt₁ : IntervalIntegrable (fun u => ∑ i : Fin N, ((1/M)*A (θ i))*(|P.eval (cos u)|^2*W (θ i-u)))
          volume (-π) π :=
        (continuous_finsetSum _ (fun i _ => continuous_const.mul (hPcont.mul (hKFun (θ i))))).intervalIntegrable _ _
      have hInt₂ : IntervalIntegrable (fun u => |P.eval (cos u)|^2*((A₀*A₁)*A u)) volume (-π) π :=
        (hAInt.const_mul _).continuousOn_mul hPcont.continuousOn
      apply intervalIntegral.integral_mono_on (by linarith only [pi_pos]) hInt₁ hInt₂
      intro u _
      convert mul_le_mul_of_nonneg_left (hMass u) (sq_nonneg |P.eval (cos u)|) using 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hWrev u (θ i)]
      ring
    _ = _ := by
      dsimp only [C,A₀,A₁]
      simp_rw [mul_left_comm (|P.eval (cos _)|^2) _ _,intervalIntegral.integral_const_mul]
      ring

end
end PersymmetricExtremals
