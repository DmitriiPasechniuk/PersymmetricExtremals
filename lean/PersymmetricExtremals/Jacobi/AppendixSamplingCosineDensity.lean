import PersymmetricExtremals.Jacobi.AppendixSamplingCosineGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The exact angular density identity in the cosine-node argument. -/
theorem appendix_cosine_sampling_density {β : ℝ} (hβ : -1<β) (t : ℝ) :
    appendixAngularWeight 1 (β+3/2) t=
      (2:ℝ)^(-(β/2+5/4))*((1+cos t)^(β/2+1/4)*|sin t|) := by
  let γ := β/2+1/4
  let v := |cos (t/2)|
  let u := |sin (t/2)|
  have hE : β+3/2=2*γ+1 := by dsimp only [γ]; ring
  have hE' : β/2+5/4=γ+1 := by dsimp only [γ]; ring
  have hCos : 1+cos t=2*v^2 := by
    have H := cos_two_mul' (t/2)
    rw [show 2*(t/2)=t by ring] at H
    dsimp only [v]
    rw [sq_abs]
    linarith only [H,sin_sq_add_cos_sq (t/2)]
  have hSin : |sin t|=2*u*v := by
    have H := sin_two_mul (t/2)
    rw [show 2*(t/2)=t by ring] at H
    rw [H,abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
  have hv₀ : 0≤v := abs_nonneg _
  change u^(1:ℝ)*v^(β+3/2)=2^(-(β/2+5/4))*((1+cos t)^γ*|sin t|)
  rw [rpow_one,hCos,hSin,hE,hE']
  by_cases hv : v=0
  · rw [hv,zero_rpow (by linarith only [hβ,hE])]
    ring
  have hv' := lt_of_le_of_ne hv₀ (Ne.symm hv)
  have hPow : (v^2)^γ=v^(2*γ) := by rw [←rpow_two v,rpow_mul hv₀]
  rw [mul_rpow (by norm_num : (0:ℝ)≤2) (sq_nonneg _),hPow,rpow_add hv',rpow_one]
  have hTwo : (2:ℝ)^(-(γ+1))*2^γ*2=1 := by
    rw [←rpow_add (by norm_num : (0:ℝ)<2),show -(γ+1)+γ= -1 by ring,rpow_neg_one]
    norm_num
  linear_combination -(u*v^(2*γ)*v)*hTwo

/-- Angular change of variables under the affine cosine map, on any centered retained arc. -/
theorem appendix_cosine_sampling_transport {β : ℝ} (hβ : -1<β) (e : ℝ) (he : e<1)
    (f : ℝ[X]) {α : ℝ} (hα : 0≤α) (hαπ : α≤π) :
    let γ := β/2+1/4
    let x (t : ℝ) := (1-e)*cos t+e
    (∫ t in (-α)..α, |f.eval (x t)|^2*appendixAngularWeight 1 (β+3/2) t)=
      (2:ℝ)^(-γ)/(1-e)*(∫ y in x α..1,
        |f.eval y|^2*(1+(y-e)/(1-e))^γ) := by
  intro γ x
  let g (y : ℝ) := |f.eval y|^2*(1+(y-e)/(1-e))^γ
  let d := 1-e
  let F (t : ℝ) := |f.eval (x t)|^2*appendixAngularWeight 1 (β+3/2) t
  have hd : 0<d := sub_pos.mpr he
  have hx (t : ℝ) : (x t-e)/d=cos t := by
    change (d*cos t+e-e)/d=cos t
    field_simp [hd.ne']
    ring
  have hEven (t : ℝ) : F (-t)=F t := by
    dsimp only [F,x]
    rw [cos_neg,appendix_angular_weight_even]
  have hCont : Continuous (fun t : ℝ => |f.eval (x t)|^2) := by dsimp only [x]; fun_prop
  have hInt₁ : IntervalIntegrable F volume (-α) 0 :=
    (appendix_angular_weight_integrable (by norm_num : (-1:ℝ)<1)
      (by linarith only [hβ] : -1<β+3/2) (-α) 0).continuousOn_mul hCont.continuousOn
  have hInt₂ : IntervalIntegrable F volume 0 α :=
    (appendix_angular_weight_integrable (by norm_num : (-1:ℝ)<1)
      (by linarith only [hβ] : -1<β+3/2) 0 α).continuousOn_mul hCont.continuousOn
  have hEvenInt : (∫ t in (-α)..α, F t)=2*(∫ t in (0:ℝ)..α, F t) := by
    have h := intervalIntegral.integral_comp_neg (f := F) (a := -α) (b := 0)
    simp only [hEven,neg_zero,neg_neg] at h
    linarith only [h,intervalIntegral.integral_add_adjacent_intervals hInt₁ hInt₂]
  have hDeriv (t : ℝ) : HasDerivAt x (-(d*sin t)) t := by
    have H := ((hasDerivAt_cos t).const_mul d).add_const e
    convert H using 1
    ring
  have hX₀ : x 0=1 := by dsimp only [x]; rw [cos_zero]; ring
  have hTransport :
      (∫ t in (0:ℝ)..α, g (x t)*(d*sin t))=∫ y in x α..1, g y := by
    have H := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (f := x) (f' := fun t => -(d*sin t)) (g := g)
      (by dsimp only [x]; fun_prop)
      (fun t _ => hDeriv t)
      (fun t ht => by
        rw [min_eq_left hα,max_eq_right hα] at ht
        exact neg_nonpos.mpr (mul_nonneg hd.le (sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.le.trans hαπ))))
    simp only [Function.comp_apply,mul_neg,intervalIntegral.integral_neg,hX₀] at H
    rw [intervalIntegral.integral_symm (f := g) (x α) 1] at H
    linarith only [H]
  let A := (2:ℝ)^(-(β/2+5/4))/d
  have hEq : (∫ t in (0:ℝ)..α, F t)=A*(∫ t in (0:ℝ)..α, g (x t)*(d*sin t)) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    rw [uIoo_of_le hα] at ht
    have hSin := sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.le.trans hαπ)
    dsimp only [F,g,A]
    rw [appendix_cosine_sampling_density hβ,abs_of_nonneg hSin,hx]
    change |f.eval (x t)|^2*((2:ℝ)^(-(β/2+5/4))*((1+cos t)^γ*sin t))=
      (2:ℝ)^(-(β/2+5/4))/d*(|f.eval (x t)|^2*(1+cos t)^γ*(d*sin t))
    field_simp [hd.ne']
  change (∫ t in (-α)..α, F t)=(2:ℝ)^(-γ)/d*_
  rw [hEvenInt,hEq,hTransport]
  have hFactor : 2*A=(2:ℝ)^(-γ)/d := by
    dsimp only [A]
    rw [show (β/2+5/4)=γ+1 by dsimp only [γ]; ring]
    have H := rpow_add (show (0:ℝ)<2 by norm_num) 1 (-(γ+1))
    rw [rpow_one,show (1:ℝ)+(-(γ+1))= -γ by ring] at H
    rw [H]
    ring
  rw [←mul_assoc,hFactor]

/-- The retained cosine arc is separated from its algebraic endpoint at scale N⁻². -/
theorem appendix_cosine_sampling_arc_floor (n : ℕ) {B t : ℝ} (hB : π≤B)
    (ht : |t|≤π-B/(((n+1)/2+1:ℕ):ℝ)) :
    1/((n:ℝ)+1)^2≤1+cos t := by
  let N := (n:ℝ)+1
  let m := (n+1)/2+1
  let v := π-|t|
  have hN : 0<N := by dsimp only [N]; positivity
  have hm : 0<(m:ℝ) := by dsimp only [m]; positivity
  have hMN : (m:ℝ)≤N := by
    have H : m≤n+1 := by dsimp only [m]; omega
    simpa only [N,Nat.cast_succ] using (show (m:ℝ)≤((n+1:ℕ):ℝ) by exact_mod_cast H)
  have hv : π/N≤v := by
    refine (div_le_div_of_nonneg_left pi_pos.le hm hMN).trans ?_
    refine (div_le_div_of_nonneg_right hB hm.le).trans ?_
    change |t|≤π-B/(m:ℝ) at ht
    dsimp only [v]
    linarith only [ht]
  have hvπ : v≤π := sub_le_self _ (abs_nonneg _)
  have hv₀ : 0≤v := (div_pos pi_pos hN).le.trans hv
  have hSin := mul_le_sin (show 0≤v/2 by linarith only [hv₀]) (show v/2≤π/2 by linarith only [hvπ])
  have hSmall : 1/N≤sin (v/2) := by
    have H := div_le_div_of_nonneg_right hv pi_pos.le
    have hEq : (π/N)/π=1/N := by field_simp [hN.ne',pi_ne_zero]
    rw [hEq] at H
    exact H.trans ((show v/π=2/π*(v/2) by ring).le.trans hSin)
  have hCos : cos t= -cos v := by
    have H : cos t=cos |t| := by rcases le_total 0 t with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h]
    rw [H,show |t|=π-v by dsimp only [v]; ring,cos_pi_sub]
  have hEq : 1+cos t=2*(sin (v/2))^2 := by
    rw [hCos]
    have h := cos_two_mul' (v/2)
    rw [show 2*(v/2)=v by ring] at h
    linarith only [h,sin_sq_add_cos_sq (v/2)]
  have H := pow_le_pow_left₀ (by positivity : 0≤1/N) hSmall 2
  rw [div_pow,one_pow] at H
  change 1/N^2≤1+cos t
  exact H.trans ((le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ)≤2)).trans_eq hEq.symm)

/-- On the retained arc the exact change of variables is bounded by the common clipped norm. -/
theorem appendix_cosine_sampling_clipped {β : ℝ} (hβ : -1<β) :
    ∃ B C : ℝ, π≤B ∧ 0<C ∧
      (∀ n : ℕ, ∀ t : ℝ,
        let N := (n:ℝ)+1
        let m := (n+1)/2+1
        |t|≤π-B/(m:ℝ) →
        let x := (1-epsilon β n)*cos t+epsilon β n
        (1/2)*(1+cos t)≤1+x ∧ 1+x≤(3/2)*(1+cos t) ∧ 1/N^2≤1+x ∧ x≤1) ∧
      ∃ n₀ : ℕ, ∀ n≥n₀, ∀ f : ℝ[X],
      let N := (n:ℝ)+1
      let m := (n+1)/2+1
      let α := π-B/(m:ℝ)
      let γ := β/2+1/4
      let x (t : ℝ) := (1-epsilon β n)*cos t+epsilon β n
      (∫ t in (-α)..α, |f.eval (x t)|^2*appendixAngularWeight 1 (β+3/2) t)≤
        C*(∫ y in (-1+1/N^2)..1, |f.eval y|^2*(1+y)^γ) := by
  obtain ⟨B₀,hB₀,hDomain₀⟩ := appendix_cosine_sampling_affine_domain hβ
  let B := max π B₀
  have hBπ : π≤B := le_max_left _ _
  have hB : 0<B := pi_pos.trans_le hBπ
  have hDomain (n : ℕ) (t : ℝ) :
      let N := (n:ℝ)+1
      let m := (n+1)/2+1
      |t|≤π-B/(m:ℝ) →
      let x := (1-epsilon β n)*cos t+epsilon β n
      (1/2)*(1+cos t)≤1+x ∧ 1+x≤(3/2)*(1+cos t) ∧ 1/N^2≤1+x ∧ x≤1 := by
    dsimp only
    intro ht
    exact hDomain₀ n t (ht.trans (sub_le_sub_left
      (div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) _))
  let γ := β/2+1/4
  let K := max ((2/3:ℝ)^γ) (2^γ)
  let C := (2:ℝ)^(-γ)*2*K
  have hC : 0<C := by dsimp only [C,K]; positivity
  let H := |(1/4:ℝ)-β^2|
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (2*B/π+2*H)
  refine ⟨B,C,hBπ,hC,hDomain,n₀,?_⟩
  intro n hn f
  let N := (n:ℝ)+1
  let m := (n+1)/2+1
  let α := π-B/(m:ℝ)
  let e := epsilon β n
  let x (t : ℝ) := (1-e)*cos t+e
  let d := 1-e
  let a := -1+1/N^2
  let g (y : ℝ) := |f.eval y|^2*(1+y)^γ
  let G (y : ℝ) := |f.eval y|^2*(1+(y-e)/d)^γ
  have hN : 0<N := by dsimp only [N]; positivity
  have hm : 0<(m:ℝ) := by dsimp only [m]; positivity
  have hn' : (n₀:ℝ)≤n := by exact_mod_cast hn
  have hm₂ : N≤2*(m:ℝ) := by
    have H : n+1≤2*m := by dsimp only [m]; omega
    dsimp only [N]
    exact_mod_cast H
  have hHalf : (1/2:ℝ)≤d := by
    have hScale := shiftedSize_lower hβ (Nat.succ_pos n)
    push_cast at hScale
    have hε : |e|≤H/N^2 := by
      rw [show e=epsilon β n from rfl,appendix_epsilon_abs]
      apply div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hN)
      have h := pow_le_pow_left₀ (by positivity : 0≤(3/4:ℝ)*N) hScale 2
      nlinarith only [h,sq_nonneg N]
    have hH : H≤N/2 := by
      dsimp only [N]
      nlinarith only [hn₀,hn',show 0≤2*B/π by positivity]
    have hNN : N≤N^2 := by
      have h : 1≤N := by dsimp only [N]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      nlinarith only [mul_nonneg hN.le (sub_nonneg.mpr h)]
    have hp : H/N^2≤1/2 := (div_le_iff₀ (sq_pos_of_pos hN)).mpr (by linarith only [hH,hNN])
    dsimp only [d]
    linarith only [(le_abs_self e).trans (hε.trans hp)]
  have hd : 0<d := (by norm_num : (0:ℝ)<1/2).trans_le hHalf
  have hα : 0≤α := by
    have hB' : B/π≤(m:ℝ) := by
      have h₀ : 2*(B/π)+2*H<(n₀:ℝ) := by
        rw [show 2*(B/π)+2*H=2*B/π+2*H by ring]
        exact hn₀
      have h₁ : 0≤H := abs_nonneg _
      change (n:ℝ)+1≤2*(m:ℝ) at hm₂
      linarith only [h₀,hn',hm₂,h₁]
    have H' : B/(m:ℝ)≤π := by
      apply (div_le_iff₀ hm).mpr
      exact ((div_le_iff₀ pi_pos).mp hB').trans_eq (by ring)
    exact sub_nonneg.mpr H'
  have hαπ : α≤π := sub_le_self _ (div_nonneg hB.le hm.le)
  have hxDomain (t : ℝ) (ht : |t|≤α) :
      (1/2)*(1+cos t)≤1+x t ∧ 1+x t≤(3/2)*(1+cos t) ∧ 1/N^2≤1+x t ∧ x t≤1 :=
    hDomain n t ht
  obtain ⟨_,_,ha,hxA⟩ := hxDomain α (by rw [abs_of_nonneg hα])
  have hax : a≤x α := by dsimp only [a]; linarith only [ha]
  have hX₀ : x 0=1 := by dsimp only [x]; rw [cos_zero]; ring
  have hT (y : ℝ) (hY : y∈Icc (x α) 1) : ∃ t∈Icc 0 α, x t=y := by
    have hCont : Continuous x := by dsimp only [x]; fun_prop
    have h := intermediate_value_Icc' hα hCont.continuousOn
    rw [hX₀] at h
    exact h hY
  have hcomp (y : ℝ) (hy : y∈Icc (x α) 1) : G y≤K*g y := by
    obtain ⟨t,ht,hy'⟩ := hT y hy
    obtain ⟨h₀,h₁,h₂,_⟩ := hxDomain t (by rw [abs_of_nonneg ht.1]; exact ht.2)
    have hY : 0<1+y := by
      rw [hy'] at h₂
      exact (show 0<1/N^2 by positivity).trans_le h₂
    rw [hy'] at h₀ h₁
    have hX : 1+(y-e)/d=1+cos t := by
      rw [←hy']
      change 1+(d*cos t+e-e)/d=1+cos t
      field_simp [hd.ne']
      ring
    have hPow := (positive_power_comparison hY (by norm_num : (0:ℝ)<2/3)
      (show (2/3:ℝ)*(1+y)≤1+cos t by linarith only [h₁])
      (show 1+cos t≤2*(1+y) by linarith only [h₀]) γ).2
    dsimp only [G,g]
    rw [hX]
    exact (mul_le_mul_of_nonneg_left hPow (sq_nonneg _)).trans_eq (by ring)
  have ha' : -1<a := by dsimp only [a]; linarith only [show 0<1/N^2 by positivity]
  have hG : ContinuousOn G (Icc (x α) 1) := by
    have hF : Continuous (fun y : ℝ => |f.eval y|^2) := by fun_prop
    apply hF.continuousOn.mul
    apply ((continuous_const.add ((continuous_id.sub continuous_const).div_const d)).continuousOn).rpow_const
    intro y hy
    left
    obtain ⟨t,ht,hEq⟩ := hT y hy
    obtain ⟨_,hU,hL,_⟩ := hxDomain t (by rw [abs_of_nonneg ht.1]; exact ht.2)
    have hEq' : 1+(y-e)/d=1+cos t := by
      rw [←hEq]
      change 1+(d*cos t+e-e)/d=1+cos t
      field_simp [hd.ne']
      ring
    have hp : 0<1+cos t := by linarith only [hU,hL,show 0<1/N^2 by positivity]
    change 1+(y-e)/d≠0
    rw [hEq']
    exact hp.ne'
  have hg : ContinuousOn g (Icc a 1) := by
    have hF : Continuous (fun y : ℝ => |f.eval y|^2) := by fun_prop
    apply hF.continuousOn.mul
    apply (continuous_const.add continuous_id).continuousOn.rpow_const
    intro y hy
    left
    exact (show 0<1+y by linarith only [ha',hy.1]).ne'
  have haxI : Icc (x α) 1⊆Icc a 1 := Icc_subset_Icc_left hax
  have hGint : IntervalIntegrable G volume (x α) 1 :=
    (show ContinuousOn G (uIcc (x α) 1) by rwa [uIcc_of_le hxA]).intervalIntegrable
  have hgInt : IntervalIntegrable g volume a 1 :=
    (show ContinuousOn g (uIcc a 1) by rwa [uIcc_of_le (hax.trans hxA)]).intervalIntegrable
  have hgInt' : IntervalIntegrable g volume (x α) 1 := hgInt.mono_set (by
    simpa only [uIcc_of_le hxA,uIcc_of_le (hax.trans hxA)] using haxI)
  have hng (y : ℝ) (hy : y∈Icc a 1) : 0≤g y := by
    have hz : 0≤1+y := by linarith only [ha',hy.1]
    dsimp only [g]
    positivity
  have hMon : (∫ y in x α..1, G y)≤K*(∫ y in a..1, g y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.integral_mono_on hxA hGint (hgInt'.const_mul K) hcomp).trans ?_
    refine intervalIntegral.integral_mono_interval hax hxA le_rfl ?_ (hgInt.const_mul K)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    exact mul_nonneg (by dsimp only [K]; positivity) (hng y (Ioc_subset_Icc_self hy))
  have hgn : 0≤∫ y in a..1, g y := intervalIntegral.integral_nonneg (hax.trans hxA) hng
  have hInv : 1/d≤(2:ℝ) := (div_le_iff₀ hd).mpr (by linarith only [hHalf])
  change (∫ t in (-α)..α, |f.eval (x t)|^2*appendixAngularWeight 1 (β+3/2) t)≤C*(∫ y in a..1, g y)
  rw [appendix_cosine_sampling_transport hβ (epsilon β n) (epsilon_lt_one hβ) f hα hαπ]
  exact (mul_le_mul_of_nonneg_left hMon (by positivity)).trans (by
    dsimp only [C]
    rw [←mul_assoc,div_eq_mul_one_div]
    have H' := mul_le_mul_of_nonneg_left hInv (rpow_nonneg (by norm_num : (0:ℝ)≤2) (-γ))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H' (by dsimp only [K]; positivity)) hgn)

end
end PersymmetricExtremals
