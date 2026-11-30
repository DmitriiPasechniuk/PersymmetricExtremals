import PersymmetricExtremals.Finite.CosineGroundSineFactorEstimate
import PersymmetricExtremals.Finite.CosineGroundLinearFactorEstimate
import PersymmetricExtremals.Finite.CosineExponential
import PersymmetricExtremals.Finite.CosineCoefficientAngles

namespace PersymmetricExtremals.Finite.CosineModel

open Real
noncomputable section

variable {γ d : ℝ}

theorem groundLinearFactor_pos (hγ : 0<γ) (hd : 0<d) (j : ℕ) :
    0<groundLinearFactor γ d j := by
  unfold groundLinearFactor center
  positivity

private theorem cosine_prefix_step_upper (hγ : 0<γ) (hd : 0<d)
    {n j : ℕ} (hj : j<n) : ((j:ℝ)+1)*step n γ d≤π := by
  rw [← size_mul_step (n := n) hγ hd]
  apply mul_le_mul_of_nonneg_right _ (step_pos hγ hd).le
  have hjn : (j:ℝ)+1≤n := by exact_mod_cast Nat.succ_le_of_lt hj
  unfold size
  linarith only [hjn,hγ,hd]

private theorem cosine_prefix_step_quadratic (hγ : 0<γ) (hd : 0<d)
    {n j : ℕ} (hj : j<n) : ((j:ℝ)+1)*(step n γ d)^2≤π^2/((j:ℝ)+1) := by
  have h := cosine_prefix_step_upper hγ hd hj
  have H := pow_le_pow_left₀ (mul_nonneg (by positivity : 0≤(j:ℝ)+1) (step_pos hγ hd).le) h 2
  apply (le_div_iff₀ (by positivity : 0<(j:ℝ)+1)).mpr
  rw [mul_pow] at H
  convert H using 1
  ring

/-- Replacing each sine by its linear argument changes one factor by the indicated relative error. -/
theorem ground_sine_factor_replacement (hγ : 0<γ) (hd : 0<d) :
    ∃ K > (0:ℝ), ∃ n₀ : ℕ, ∀ n≥n₀, ∀ j<n, (j:ℝ)≤((n:ℝ)+1)/2+2 →
      |groundSineFactor n γ d j/groundLinearFactor γ d j-1|≤
        K*((j:ℝ)+1)*(step n γ d)^2 := by
  obtain ⟨A,hA,n₀,hLog⟩ := ground_sine_factor_log_error hγ hd
  let T := A*π^2
  refine ⟨exp T*A,by positivity,n₀,?_⟩
  intro n hn j hj hRange
  let r := groundSineFactor n γ d j/groundLinearFactor γ d j
  let h := step n γ d
  have hr : 0<r := div_pos (groundSineFactor_pos hγ hd hj) (groundLinearFactor_pos hγ hd j)
  have h₁ : |log r|≤A*((j:ℝ)+1)*h^2 := by
    dsimp only [r]
    rw [log_div (groundSineFactor_pos hγ hd hj).ne' (groundLinearFactor_pos hγ hd j).ne']
    exact hLog n hn j hRange
  have h₂ : |log r|≤T := by
    calc
      _ ≤ A*(((j:ℝ)+1)*h^2) := h₁.trans_eq (mul_assoc _ _ _)
      _ ≤ A*(π^2/((j:ℝ)+1)) := mul_le_mul_of_nonneg_left
        (cosine_prefix_step_quadratic hγ hd hj) hA.le
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_self (sq_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg j))) hA.le
  have hT : 0≤T := by dsimp only [T]; positivity
  have h := exp_sub_exp_bound (y := 0) h₂ (by simpa only [abs_zero] using hT)
  rw [exp_log hr,exp_zero,sub_zero] at h
  calc
    _ ≤ exp T*|log r| := h
    _ ≤ exp T*(A*((j:ℝ)+1)*step n γ d ^2) := mul_le_mul_of_nonneg_left h₁ (exp_pos _).le
    _ = _ := by ring

/-- The relative product error is bounded at the scale `m²h²`. -/
theorem ground_sine_product_replacement (hγ : 0<γ) (hd : 0<d) :
    ∃ K > (0:ℝ), ∃ n₀ : ℕ, ∀ n≥n₀, ∀ m≤n, (m:ℝ)≤((n:ℝ)+1)/2+2 →
      let h := step n γ d
      let r := (∏ j ∈ Finset.range m, groundSineFactor n γ d j)/
        (∏ j ∈ Finset.range m, groundLinearFactor γ d j)
      exp (-(K*(m:ℝ)^2*h^2))≤r ∧ r≤exp (K*(m:ℝ)^2*h^2) ∧
      exp (-(K*π^2))≤r ∧ r≤exp (K*π^2) := by
  obtain ⟨K,hK,n₀,hLog⟩ := ground_sine_factor_log_error hγ hd
  refine ⟨K,hK,n₀,?_⟩
  intro n hn m hm hRange
  dsimp only
  let h := step n γ d
  let f := groundSineFactor n γ d
  let g := groundLinearFactor γ d
  let r := (∏ j ∈ Finset.range m, f j)/(∏ j ∈ Finset.range m, g j)
  have hf (j : ℕ) (hj : j∈Finset.range m) : 0<f j :=
    groundSineFactor_pos hγ hd ((Finset.mem_range.mp hj).trans_le hm)
  have hg (j : ℕ) (_ : j∈Finset.range m) : 0<g j := groundLinearFactor_pos hγ hd j
  have hF := Finset.prod_pos hf
  have hG := Finset.prod_pos hg
  have hr : 0<r := div_pos hF hG
  have hEq : log r=∑ j ∈ Finset.range m, (log (f j)-log (g j)) := by
    dsimp only [r]
    rw [log_div hF.ne' hG.ne',log_prod (fun j hj => (hf j hj).ne'),
      log_prod (fun j hj => (hg j hj).ne'),Finset.sum_sub_distrib]
  have hNorm : |log r|≤K*(m:ℝ)^2*h^2 := by
    rw [hEq]
    calc
      _ ≤ ∑ j ∈ Finset.range m, |log (f j)-log (g j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range m, K*(m:ℝ)*h^2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hjm : (j:ℝ)+1≤m := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        have hjm' : (j:ℝ)≤m := by linarith only [hjm]
        exact (hLog n hn j (hjm'.trans hRange)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjm hK.le) (sq_nonneg _))
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
  have hMh : (m:ℝ)*h≤π := by
    rw [← size_mul_step (n := n) hγ hd]
    apply mul_le_mul_of_nonneg_right _ (step_pos hγ hd).le
    have H : (m:ℝ)≤n := by exact_mod_cast hm
    unfold size
    linarith only [H,hγ,hd]
  have hBound : K*(m:ℝ)^2*h^2≤K*π^2 := by
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (step_pos hγ hd).le) hMh 2) hK.le
  have hL := exp_le_exp.mpr (abs_le.mp hNorm).1
  have hU := exp_le_exp.mpr (abs_le.mp hNorm).2
  rw [exp_log hr] at hL hU
  exact ⟨hL,hU,(exp_le_exp.mpr (neg_le_neg hBound)).trans hL,hU.trans (exp_le_exp.mpr hBound)⟩

/-- Every factor of the sine product differs from one at the stated order. -/
theorem ground_sine_factor_adjacent_order (hγ : 0<γ) (hd : 0<d) :
    ∃ K > (0:ℝ), ∃ n₀ : ℕ, ∀ n≥n₀, ∀ j<n, (j:ℝ)≤((n:ℝ)+1)/2+2 →
      |groundSineFactor n γ d j-1|≤K/((j:ℝ)+1) := by
  obtain ⟨A,hA,n₀,hSine⟩ := ground_sine_factor_log_error hγ hd
  obtain ⟨D,hD,hLinear⟩ := ground_linear_factor_log_quadratic hγ hd
  let T := |2*γ-1|+D+A*π^2
  have hT : 0<T := by dsimp only [T]; positivity
  refine ⟨exp T*T,by positivity,n₀,?_⟩
  intro n hn j hj hRange
  let u := (j:ℝ)+1
  let r := groundSineFactor n γ d j
  let s := groundLinearFactor γ d j
  let k := 2*γ-1
  have hu : 0<u := by dsimp only [u]; positivity
  have hu₁ : 1≤u := le_add_of_nonneg_left (Nat.cast_nonneg j)
  have hr : 0<r := groundSineFactor_pos hγ hd hj
  have hInc : |log (u+1)-log u|≤1/u := by
    rw [← log_div (by positivity : 0<u+1).ne' hu.ne']
    have huq : 0<(u+1)/u := div_pos (by positivity) hu
    have h₁ : 1≤(u+1)/u := (one_le_div hu).mpr (by linarith)
    rw [abs_of_nonneg (log_nonneg h₁)]
    exact (log_le_sub_one_of_pos huq).trans_eq (by rw [add_div,div_self hu.ne']; ring)
  have hS₁ : |log r-log s|≤A*π^2/u := by
    calc
      _ ≤ A*(u*step n γ d ^2) := (hSine n hn j hRange).trans_eq (mul_assoc _ _ _)
      _ ≤ A*(π^2/u) := mul_le_mul_of_nonneg_left (cosine_prefix_step_quadratic hγ hd hj) hA.le
      _ = _ := by rw [mul_div_assoc]
  have hL₁ : |log s-k*(log (u+1)-log u)|≤D/u := by
    have H := hLinear j
    change |log s-k*(log ((j:ℝ)+2)-log ((j:ℝ)+1))|≤D/u^2 at H
    rw [show (j:ℝ)+2=u+1 by dsimp only [u]; ring] at H
    have hU₂ : u≤u^2 := by nlinarith only [mul_nonneg hu.le (sub_nonneg.mpr hu₁)]
    exact H.trans (div_le_div_of_nonneg_left hD.le hu hU₂)
  have hLog : |log r|≤T/u := by
    rw [show log r=(log r-log s)+(log s-k*(log (u+1)-log u))+k*(log (u+1)-log u) by ring]
    calc
      _ ≤ |log r-log s|+|log s-k*(log (u+1)-log u)|+|k*(log (u+1)-log u)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ A*π^2/u+D/u+|k| *(1/u) := by
        rw [abs_mul]
        exact add_le_add (add_le_add hS₁ hL₁) (mul_le_mul_of_nonneg_left hInc (abs_nonneg _))
      _ = _ := by dsimp only [T,k]; ring
  have H := exp_sub_exp_bound (y := 0) (hLog.trans (div_le_self hT.le hu₁))
    (by simpa only [abs_zero] using hT.le)
  rw [exp_log hr,exp_zero,sub_zero] at H
  calc
    _ ≤ exp T*|log r| := H
    _ ≤ exp T*(T/u) := mul_le_mul_of_nonneg_left hLog (exp_pos _).le
    _ = _ := by rw [mul_div_assoc]

/-- The sine prefactor in the adjacent ground-state ratio also tends to one at the stated order. -/
theorem ground_sine_prefactor_adjacent_order (hγ : 0<γ) (hd : 0<d) :
    ∃ K > (0:ℝ), ∃ n₀ : ℕ, ∀ n≥n₀, ∀ j<n, (j:ℝ)≤((n:ℝ)+1)/2+2 →
      let S := sine n γ d
      let v := center γ d
      |S ((j:ℝ)+v+1)/S ((j:ℝ)+v)-1|≤K/((j:ℝ)+1) := by
  obtain ⟨n₀,hSector⟩ := coefficient_angle_sector hγ hd
  let v := center γ d
  let c := min (1:ℝ) v
  have hv : 0<v := by dsimp only [v,center]; positivity
  have hc : 0<c := lt_min zero_lt_one hv
  refine ⟨π/c,div_pos pi_pos hc,n₀,?_⟩
  intro n hn j _ hRange
  dsimp only
  let h := step n γ d
  let x := ((j:ℝ)+v)*h
  let y := ((j:ℝ)+v+1)*h
  have hh : 0<h := step_pos hγ hd
  have hj : 0≤(j:ℝ) := by positivity
  have hx : 0<x := mul_pos (add_pos_of_nonneg_of_pos hj hv) hh
  have hUpper : x≤2*π/3 := by
    by_cases hz : j=0
    · have hvN : v≤size n γ d/2 := by
        dsimp only [v,center,size]
        linarith only [Nat.cast_nonneg (α := ℝ) n]
      calc
        _ = v*h := by dsimp only [x]; rw [hz,Nat.cast_zero,zero_add]
        _ ≤ (size n γ d/2)*h := mul_le_mul_of_nonneg_right hvN hh.le
        _ = π/2 := by rw [div_mul_eq_mul_div,size_mul_step hγ hd]
        _ ≤ _ := by linarith only [pi_pos]
    · have hvRange : v∈Set.Icc (-1/2:ℝ) (γ+d+1) := by
        dsimp only [v,center]
        exact ⟨by linarith only [hγ,hd],by linarith only [hγ,hd]⟩
      exact (hSector n hn j (by omega) (hRange.trans (by linarith)) v hvRange).2
  have hLower := sine_lower_two_thirds hx.le hUpper
  have hS : 0<sin x := (div_pos hx pi_pos).trans_le hLower
  have hSin : |sin y-sin x|≤h := by
    have H := abs_sin_sub_sin_le y x
    rwa [show y-x=h by dsimp only [y,x]; ring,abs_of_pos hh] at H
  have hScale : c*((j:ℝ)+1)≤(j:ℝ)+v := by
    rw [mul_add,mul_one]
    exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) v) hj)
      (min_le_right (1:ℝ) v)
  change |sin y/sin x-1|≤(π/c)/((j:ℝ)+1)
  rw [show sin y/sin x-1=(sin y-sin x)/sin x by rw [sub_div,div_self hS.ne'],
    abs_div,abs_of_pos hS]
  calc
    _ ≤ h/sin x := div_le_div_of_nonneg_right hSin hS.le
    _ ≤ h/(x/π) := div_le_div_of_nonneg_left hh.le (div_pos hx pi_pos) hLower
    _ = π/((j:ℝ)+v) := by
      dsimp only [x]
      field_simp [hh.ne',pi_ne_zero,(add_pos_of_nonneg_of_pos hj hv).ne']
    _ ≤ π/(c*((j:ℝ)+1)) := div_le_div_of_nonneg_left pi_pos.le (by positivity) hScale
    _ = _ := by rw [div_div]

end
end PersymmetricExtremals.Finite.CosineModel
