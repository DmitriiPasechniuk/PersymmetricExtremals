import PersymmetricExtremals.Finite.CosineCoefficientAngles

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
noncomputable section

variable {γ d : ℝ}

/-- The linear correction in the logarithms of the two sine coefficients. -/
def cosineCoefficientCorrection (n : ℕ) (γ d : ℝ) (m : ℕ) : ℝ :=
  let h := step n γ d
  let t := ((m:ℝ)+center γ d)*h
  γ*h*(cos t/sin t)

theorem cosine_coefficients_log_linear (hγ : 0<γ) (hd : 0<d) :
    ∃ A > (0:ℝ), ∃ n₀ : ℕ,
      ∀ n≥n₀, ∀ m : ℕ, 1≤m → (m:ℝ)≤((n:ℝ)+1)/2+3 →
      |log (B n γ d m)-cosineCoefficientCorrection n γ d m|≤A/(m:ℝ)^2 ∧
      |log (C n γ d m)+cosineCoefficientCorrection n γ d m|≤A/(m:ℝ)^2 := by
  obtain ⟨n₁,hSector⟩ := coefficient_angle_sector hγ hd
  obtain ⟨n₂,hTaylor⟩ := log_sine_shift_linear hγ hd
  let K := (2*π*(γ+d+1))^2
  refine ⟨4*K,by dsimp only [K]; positivity,max n₁ n₂,?_⟩
  intro n hn m hm hM
  let v := center γ d
  let h := step n γ d
  let T := ((m:ℝ)+v)*h
  let g := h*(cos T/sin T)
  let s (r : ℝ) := sine n γ d ((m:ℝ)+r)
  let f (r : ℝ) := log (s r)
  let E (r : ℝ) := f r-f v-(r-v)*g
  let M := K/(m:ℝ)^2
  let I := Icc (-1/2:ℝ) (γ+d+1)
  have h₁ : n₁≤n := (le_max_left _ _).trans hn
  have h₂ : n₂≤n := (le_max_right _ _).trans hn
  have hm' : 0<(m:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have hStep : 0<h := step_pos hγ hd
  have hS (r : ℝ) (hr : r∈I) : 0<s r := by
    obtain ⟨hl,hu⟩ := hSector n h₁ m hm hM r hr
    apply sin_pos_of_pos_of_lt_pi
    · exact (show 0<((m:ℝ)/2)*h by positivity).trans_le hl
    · exact hu.trans_lt (by linarith only [pi_pos])
  have hE (r : ℝ) (hr : r∈I) : -M≤E r ∧ E r≤M := by
    refine abs_le.mp ?_
    simpa only [E,f,s,v,h,T,g,M,K,mul_assoc] using hTaylor n h₂ m hm hM r hr
  have hV : v∈I := by dsimp [v,center,I]; constructor <;> linarith only [hγ,hd]
  have hVPlus : v+1/2∈I := by dsimp [v,center,I]; constructor <;> linarith only [hγ,hd]
  have hVMinus : v-1/2∈I := by dsimp [v,center,I]; constructor <;> linarith only [hγ,hd]
  have hG : γ+1/2∈I := by dsimp [I]; constructor <;> linarith only [hγ,hd]
  have hVV : 2*v∈I := by dsimp [v,center,I]; constructor <;> linarith only [hγ,hd]
  have hZ : (0:ℝ)∈I := by dsimp [I]; constructor <;> linarith only [hγ,hd]
  have hD : d-1/2∈I := by dsimp [I]; constructor <;> linarith only [hγ,hd]
  have hB : log (B n γ d m)=f (γ+1/2)+f (2*v)-(f v+f (v+1/2)) := by
    unfold B
    dsimp only
    change log (sine n γ d ((m:ℝ)+γ+1/2)*s (2*v)/(s v*sine n γ d ((m:ℝ)+v+1/2)))=_
    rw [show (m:ℝ)+γ+1/2=(m:ℝ)+(γ+1/2) by ring,
      show (m:ℝ)+v+1/2=(m:ℝ)+(v+1/2) by ring]
    change log (s (γ+1/2)*s (2*v)/(s v*s (v+1/2)))=_
    rw [log_div (mul_ne_zero (hS _ hG).ne' (hS _ hVV).ne')
      (mul_ne_zero (hS _ hV).ne' (hS _ hVPlus).ne'),
      log_mul (hS _ hG).ne' (hS _ hVV).ne',log_mul (hS _ hV).ne' (hS _ hVPlus).ne']
  have hC : log (C n γ d m)=f 0+f (d-1/2)-(f (v-1/2)+f v) := by
    unfold C
    dsimp only
    change log (sine n γ d m*sine n γ d ((m:ℝ)+d-1/2)/
      (sine n γ d ((m:ℝ)+v-1/2)*s v))=_
    rw [show (m:ℝ)+d-1/2=(m:ℝ)+(d-1/2) by ring,
      show (m:ℝ)+v-1/2=(m:ℝ)+(v-1/2) by ring]
    have hZ' : 0<sine n γ d m := by simpa only [s,add_zero] using hS 0 hZ
    rw [log_div (mul_ne_zero hZ'.ne' (hS _ hD).ne') (mul_ne_zero (hS _ hVMinus).ne' (hS _ hV).ne'),
      log_mul hZ'.ne' (hS _ hD).ne',log_mul (hS _ hVMinus).ne' (hS _ hV).ne']
    simp only [f,s,add_zero]
  have hBE : log (B n γ d m)-cosineCoefficientCorrection n γ d m =
      E (γ+1/2)+E (2*v)-E v-E (v+1/2) := by
    rw [hB]
    change _-γ*h*(cos T/sin T)=_
    dsimp only [E,g]
    ring
  have hCE : log (C n γ d m)+cosineCoefficientCorrection n γ d m =
      E 0+E (d-1/2)-E (v-1/2)-E v := by
    rw [hC]
    change _+γ*h*(cos T/sin T)=_
    dsimp only [E,g,v,center]
    ring
  rw [hBE,hCE,show 4*K/(m:ℝ)^2=4*M by dsimp only [M]; ring,abs_le,abs_le]
  obtain ⟨hvl,hvu⟩ := hE v hV
  obtain ⟨hpl,hpu⟩ := hE (v+1/2) hVPlus
  obtain ⟨hnl,hnu⟩ := hE (v-1/2) hVMinus
  obtain ⟨hgl,hgu⟩ := hE (γ+1/2) hG
  obtain ⟨hvl',hvu'⟩ := hE (2*v) hVV
  obtain ⟨hzl,hzu⟩ := hE 0 hZ
  obtain ⟨hdl,hdu⟩ := hE (d-1/2) hD
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [hgl,hvl',hvu,hpu]
  · linarith only [hgu,hvu',hvl,hpl]
  · linarith only [hzl,hdl,hnu,hvu]
  · linarith only [hzu,hdu,hnl,hvl]

theorem cosine_coefficient_correction_bounds (hγ : 0<γ) (hd : 0<d) :
    ∃ A > (0:ℝ), ∃ n₀ : ℕ,
      ∀ n≥n₀, ∀ m : ℕ, 1≤m → (m:ℝ)≤((n:ℝ)+1)/2+2 →
      |cosineCoefficientCorrection n γ d m|≤A/(m:ℝ) ∧
      |cosineCoefficientCorrection n γ d m-cosineCoefficientCorrection n γ d (m+1)|≤A/(m:ℝ)^2 := by
  obtain ⟨n₀,hSector⟩ := coefficient_angle_sector hγ hd
  let A := 1+γ*π+4*γ*π^2
  refine ⟨A,by dsimp only [A]; positivity,n₀,?_⟩
  intro n hn m hm hM
  let v := center γ d
  let h := step n γ d
  let a := ((m:ℝ)/2)*h
  let t := ((m:ℝ)+v)*h
  let u := ((m:ℝ)+1+v)*h
  let f (x : ℝ) := cos x/sin x
  have hv : 0<v := by dsimp only [v,center]; positivity
  have hI : v∈Icc (-1/2:ℝ) (γ+d+1) := by
    dsimp only [v,center]
    constructor <;> linarith only [hγ,hd]
  have hm' : 0<(m:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have hh : 0<h := step_pos hγ hd
  have ha : 0<a := by dsimp only [a]; positivity
  have ht : t∈Icc a (2*π/3) := hSector n hn m hm (hM.trans (by linarith)) v hI
  have h₁ : (m:ℝ)+1≤((n:ℝ)+1)/2+3 := by linarith only [hM]
  have hu₀ : ((m:ℝ)+1)/2*h≤u ∧ u≤2*π/3 := by
    simpa only [Nat.cast_succ,u,h] using
      hSector n hn (m+1) (by omega) (by simpa only [Nat.cast_succ] using h₁) v hI
  have hu : u∈Icc a (2*π/3) := ⟨(mul_le_mul_of_nonneg_right (by linarith) hh.le).trans hu₀.1,hu₀.2⟩
  have htu : |t-u|=h := by
    rw [show t-u= -h by dsimp only [t,u]; ring,abs_neg,abs_of_pos hh]
  constructor
  · have ht₀ : 0<t := ha.trans_le ht.1
    change |γ*h*f t|≤A/(m:ℝ)
    rw [abs_mul,abs_of_nonneg (mul_nonneg hγ.le hh.le)]
    calc
      _ ≤ γ*h*(π/t) := mul_le_mul_of_nonneg_left (abs_cosine_div_sine ht₀ ht.2) (by positivity)
      _ ≤ γ*h*(π/((m:ℝ)*h)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_left pi_pos.le (by positivity)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hv.le) hh.le)
      _ = γ*π/(m:ℝ) := by field_simp [hm'.ne',hh.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (by
        dsimp only [A]
        have h : 0≤4*γ*π^2 := by positivity
        linarith only [h]) hm'.le
  · simp only [cosineCoefficientCorrection,Nat.cast_succ]
    change |γ*h*f t-γ*h*f u|≤A/(m:ℝ)^2
    rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hγ.le hh.le)]
    calc
      _ ≤ γ*h*((π/a)^2*|t-u|) := mul_le_mul_of_nonneg_left
        (cosine_div_sine_lipschitz ha ht hu) (by positivity)
      _ = 4*γ*π^2/(m:ℝ)^2 := by
        rw [htu]
        dsimp only [a]
        field_simp [hm'.ne',hh.ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (by
        dsimp only [A]
        have h : 0≤γ*π := by positivity
        linarith only [h]) (sq_nonneg _)

end
end PersymmetricExtremals.Finite.CosineModel
