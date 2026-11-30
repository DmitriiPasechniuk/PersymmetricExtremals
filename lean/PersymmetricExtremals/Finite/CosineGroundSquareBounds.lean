import PersymmetricExtremals.Finite.CosineCoefficientAngles
import PersymmetricExtremals.Finite.CosineGroundFactorSums

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set Chains
noncomputable section

variable {γ d : ℝ}

private theorem cosine_sine_prefactor_bounds (hγ : 0<γ) (hd : 0<d)
    {n : ℕ} {x y : ℝ} (hxy : 0<y) (hle : y≤x)
    (high : x*step n γ d≤2*π/3) :
    x/(π*y)≤sine n γ d x/sine n γ d y ∧ sine n γ d x/sine n γ d y≤π*x/y := by
  let h := step n γ d
  have hh : 0<h := step_pos hγ hd
  have hx : 0<x := hxy.trans_le hle
  have hu : y*h≤2*π/3 := (mul_le_mul_of_nonneg_right hle hh.le).trans high
  have hxL := sine_lower_two_thirds (mul_nonneg hx.le hh.le) high
  have hyL := sine_lower_two_thirds (mul_nonneg hxy.le hh.le) hu
  have hxU := sin_le (mul_nonneg hx.le hh.le)
  have hyU := sin_le (mul_nonneg hxy.le hh.le)
  have hxS := (div_pos (mul_pos hx hh) pi_pos).trans_le hxL
  have hyS := (div_pos (mul_pos hxy hh) pi_pos).trans_le hyL
  change x/(π*y)≤sin (x*h)/sin (y*h) ∧ sin (x*h)/sin (y*h)≤π*x/y
  constructor
  · calc
      _ = (x*h/π)/(y*h) := by field_simp [pi_ne_zero,hxy.ne',hh.ne']
      _ ≤ sin (x*h)/(y*h) := div_le_div_of_nonneg_right hxL (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hxS.le hyS hyU
  · calc
      _ ≤ (x*h)/sin (y*h) := div_le_div_of_nonneg_right hxU hyS.le
      _ ≤ (x*h)/(y*h/π) := div_le_div_of_nonneg_left (by positivity) (by positivity) hyL
      _ = _ := by field_simp [pi_ne_zero,hxy.ne',hh.ne']

/-- Uniform squared ground-state bounds on the first half after a finite size threshold. -/
theorem cosine_bulk_ground_square_bounds (hγ : 0<γ) (hd : 0<d) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ n₀ : ℕ,
      ∀ n≥n₀, ∀ m : Fin (n+1), (m.val:ℝ)≤((n:ℝ)+1)/2+2 →
      let T := ((m.val:ℝ)+1)^(2*γ)
      let u := ground n γ d hγ hd m
      c*T≤u^2 ∧ u^2≤C*T := by
  obtain ⟨A,hA,n₁,hSum⟩ := ground_sine_product_log_power hγ hd
  obtain ⟨n₂,hSector⟩ := coefficient_angle_sector hγ hd
  let v := center γ d
  let c := min 1 v/(π*v)*exp (-A)
  let C := π*(max 1 v)/v*exp A
  have hv : 0<v := by dsimp only [v,center]; positivity
  have hmin : 0<min 1 v := lt_min zero_lt_one hv
  have hmax : 0<max 1 v := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨min 1 c,max 1 C,lt_min zero_lt_one (by dsimp only [c]; positivity),
    zero_lt_one.trans_le (le_max_left _ _),max n₁ n₂,?_⟩
  intro n hn m hRange
  dsimp only
  let k := m.val
  let x := (k:ℝ)+1
  let R := sine n γ d ((k:ℝ)+v)/sine n γ d v
  let F := ∏ j ∈ Finset.range k, groundSineFactor n γ d j
  have hx : 0<x := by dsimp only [x]; positivity
  have hk : k≤n := Nat.le_of_lt_succ m.isLt
  have hk₀ : 0≤(k:ℝ) := by positivity
  have h₁ : n₁≤n := (le_max_left _ _).trans hn
  have h₂ : n₂≤n := (le_max_right _ _).trans hn
  by_cases hm₀ : k=0
  · have hm : m=0 := Fin.ext hm₀
    have hu : ground n γ d hγ hd 0=1 := groundState_first _ _
    simp only [hm,Fin.val_zero,Nat.cast_zero,zero_add,one_rpow,hu,one_pow,mul_one]
    exact ⟨min_le_left _ _,le_max_left _ _⟩
  have hm₁ : 1≤k := by omega
  have hvI : v∈Icc (-1/2:ℝ) (γ+d+1) := by
    dsimp only [v,center]
    exact ⟨by linarith only [hγ,hd],by linarith only [hγ,hd]⟩
  have hArg : ((k:ℝ)+v)*step n γ d≤2*π/3 :=
    (hSector n h₂ k hm₁ (hRange.trans (by linarith)) v hvI).2
  obtain ⟨hRL,hRU⟩ := cosine_sine_prefactor_bounds hγ hd hv (le_add_of_nonneg_left hk₀) hArg
  have hLR : min 1 v/(π*v)*x≤R := by
    have hLinear : min 1 v*x≤(k:ℝ)+v := by
      dsimp only [x]
      rw [mul_add,mul_one]
      exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) v) hk₀)
        (min_le_right (1:ℝ) v)
    calc
      _ = (min 1 v*x)/(π*v) := by ring
      _ ≤ ((k:ℝ)+v)/(π*v) := div_le_div_of_nonneg_right hLinear (by positivity)
      _ ≤ _ := hRL
  have hUR : R≤π*(max 1 v)/v*x := by
    calc
      _ ≤ π*((k:ℝ)+v)/v := hRU
      _ ≤ π*(max 1 v*x)/v := by
        apply div_le_div_of_nonneg_right _ hv.le
        apply mul_le_mul_of_nonneg_left _ pi_pos.le
        dsimp only [x]
        rw [mul_add,mul_one]
        exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) v) hk₀)
          (le_max_right (1:ℝ) v)
      _ = _ := by ring
  have hFactor (j : ℕ) (hj : j∈Finset.range k) : 0<groundSineFactor n γ d j :=
    groundSineFactor_pos hγ hd ((Finset.mem_range.mp hj).trans_le hk)
  have hF : 0<F := Finset.prod_pos hFactor
  have hLog : |log F-(2*γ-1)*log x|≤A := by
    rw [show log F=∑ j ∈ Finset.range k, log (groundSineFactor n γ d j) from
      log_prod (fun j hj => (hFactor j hj).ne')]
    exact hSum n h₁ k hk hRange
  have hPow : exp ((2*γ-1)*log x)=x^(2*γ-1) := by rw [← log_rpow hx,exp_log (rpow_pos_of_pos hx _)]
  have hFLo : exp (-A)*x^(2*γ-1)≤F := by
    have H := exp_le_exp.mpr (show -A+(2*γ-1)*log x≤log F by linarith only [(abs_le.mp hLog).1])
    rwa [exp_add,hPow,exp_log hF] at H
  have hFHi : F≤exp A*x^(2*γ-1) := by
    have H := exp_le_exp.mpr (show log F≤A+(2*γ-1)*log x by linarith only [(abs_le.mp hLog).2])
    rwa [exp_add,hPow,exp_log hF] at H
  have hSquare : (ground n γ d hγ hd m)^2=R*F := ground_square_sine_product hγ hd m
  have hxPow : x*x^(2*γ-1)=x^(2*γ) := by
    calc
      _ = x^(1:ℝ)*x^(2*γ-1) := congrArg (fun y => y*x^(2*γ-1)) (rpow_one x).symm
      _ = _ := by rw [← rpow_add hx,show 1+(2*γ-1)=2*γ by ring]
  change min 1 c*x^(2*γ)≤(ground n γ d hγ hd m)^2 ∧
    (ground n γ d hγ hd m)^2≤max 1 C*x^(2*γ)
  rw [hSquare]
  constructor
  · calc
      _ ≤ c*x^(2*γ) := mul_le_mul_of_nonneg_right (min_le_right _ _) (rpow_nonneg hx.le _)
      _ = (min 1 v/(π*v)*x)*(exp (-A)*x^(2*γ-1)) := by
        rw [← hxPow]
        dsimp only [c]
        ring
      _ ≤ _ := mul_le_mul hLR hFLo (by positivity) ((by positivity : 0≤min 1 v/(π*v)*x).trans hLR)
  · calc
      _ ≤ (π*(max 1 v)/v*x)*(exp A*x^(2*γ-1)) := mul_le_mul hUR hFHi hF.le (by positivity)
      _ = C*x^(2*γ) := by rw [← hxPow]; dsimp only [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hx.le _)

end
end PersymmetricExtremals.Finite.CosineModel
