import PersymmetricExtremals.Finite.CosineLargeAngleInitial
import PersymmetricExtremals.Finite.CosineOscillationGrowth

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
noncomputable section

/-- The large-angle estimate in all dimensions where the sine is uniformly separated from other zeros. -/
theorem cosine_large_angle_envelope {γ d : ℝ} (hγ : 0<γ) (hd : 0<d) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 7≤n → ∀ m : ℕ, m≤n → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      ∀ θ∈cosineEnvelopeStrip n, 2<((m:ℝ)+1)*‖θ‖ →
      ‖complexModelValue n hγ hd m (Complex.cos θ)‖≤C*‖θ‖^(-γ) := by
  obtain ⟨U,hU,hStep⟩ := cosine_model_oscillation_step hγ hd
  obtain ⟨B,hB,hInitial⟩ := cosine_oscillation_initial_bound hγ hd
  obtain ⟨a,ha,hSine⟩ := cosine_envelope_sine_lower
  let T := π+4
  let D := exp (2+U)*B/(2*a)
  let C := max D (T^γ)
  have hT : 0<T := by dsimp only [T]; positivity
  have hD : 0<D := by dsimp only [D]; positivity
  have hC : 0<C := hD.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro n hn m hm hRange θ hθ hLarge
  let r := ‖θ‖
  let k := ⌊1/r⌋₊
  let p (j : ℕ) := complexModelValue n hγ hd j (Complex.cos θ)
  let α := cosineOscillationNorm θ p
  have hr : 0<r := by
    have H : 0<((m:ℝ)+1)*r := zero_lt_two.trans hLarge
    exact pos_of_mul_pos_right H (by positivity)
  have hθ₀ : θ≠0 := norm_pos_iff.mp hr
  change ‖p m‖≤C*r^(-γ)
  by_cases hm₀ : m=0
  · have h0 : ‖p m‖=1 := by simp [hm₀,p,complexModelValue]
    rw [h0]
    have hrT : r≤T := cosine_envelope_norm_le hθ
    have hpow : r^γ≤T^γ := rpow_le_rpow hr.le hrT hγ.le
    have hT₁ : 1≤T^γ*r^(-γ) := by
      rw [rpow_neg hr.le,← div_eq_mul_inv]
      exact (one_le_div (rpow_pos_of_pos hr γ)).mpr hpow
    exact hT₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hr.le _))
  have hmPos : 0<m := Nat.pos_of_ne_zero hm₀
  obtain ⟨hk,_,hKr⟩ := cosine_large_start_index hr hmPos hLarge
  have hmLt : m<n := by
    have hn' : (7:ℝ)≤n := by exact_mod_cast hn
    by_contra! hc
    have he : m=n := le_antisymm hm hc
    rw [he] at hRange
    linarith only [hRange,hn']
  have hInit : α k≤B*r^(1-γ) := hInitial n m hm hmPos hRange θ hθ hLarge
  have hα (j : ℕ) : 0≤α j := by dsimp only [α,cosineOscillationNorm]; positivity
  have hShift (j : ℕ) (hj₀ : k<j) (hj₁ : j≤m) :
      α j≤(exp |θ.im|+(U/r)/((j:ℝ)+1)^2)*α (j-1) := by
    have hj' : j<n := hj₁.trans_lt hmLt
    have hj'' : 1≤j := by omega
    have hjm : (j:ℝ)≤m := by exact_mod_cast hj₁
    have hR : (j:ℝ)+1≤((n:ℝ)+1)/2+2 := by linarith only [hjm,hRange]
    have H := hStep n hn θ hθ hθ₀ j hj' hj'' hR
    change α j≤(exp |θ.im|+U/(((j:ℝ)+1)^2*r))*α (j-1) at H
    simpa only [div_div,mul_comm r] using H
  have hIter := cosine_oscillation_growth α hα hk.le (abs_nonneg θ.im)
    (div_nonneg hU.le hr.le) hShift
  have hT₀ : ((m:ℝ)-(k:ℝ))*|θ.im|≤2 := by
    have H : (m:ℝ)-(k:ℝ)≤((n:ℝ)+1) := by
      have hmn : (m:ℝ)≤n := by exact_mod_cast hm
      linarith only [hmn,Nat.cast_nonneg (α := ℝ) k]
    have hM : 0<(n:ℝ)+1 := by positivity
    calc
      _ ≤ ((n:ℝ)+1)*(2/((n:ℝ)+1)) := mul_le_mul H hθ.2 (abs_nonneg _) hM.le
      _ = _ := by field_simp [hM.ne']
  have hT₁ : (U/r)/((k:ℝ)+1)≤U := by
    rw [div_div,mul_comm r]
    exact div_le_self hU.le hKr
  have hαm : α m≤exp (2+U)*(B*r^(1-γ)) := hIter.trans
    (mul_le_mul (exp_le_exp.mpr (add_le_add hT₀ hT₁)) hInit (hα _) (exp_pos _).le)
  have hS : a*r≤‖Complex.sin θ‖ := hSine n hn θ hθ
  have hSin : 0<‖Complex.sin θ‖ := (mul_pos ha hr).trans_le hS
  have hval : ‖p m‖≤α m/(2*a*r) := by
    refine (cosine_oscillation_value_bound θ p m hSin).trans
      (div_le_div_of_nonneg_left (hα _) (mul_pos (mul_pos (by norm_num) ha) hr) ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hS (by norm_num)
  have hrPow : r^(1-γ)/r=r^(-γ) := by
    calc
      _ = r^(1-γ)/r^(1:ℝ) := by rw [rpow_one]
      _ = _ := by rw [← rpow_sub hr,show 1-γ-1= -γ by ring]
  calc
    _ ≤ α m/(2*a*r) := hval
    _ ≤ (exp (2+U)*(B*r^(1-γ)))/(2*a*r) := div_le_div_of_nonneg_right hαm (by positivity)
    _ = D*(r^(1-γ)/r) := by dsimp only [D]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ = D*r^(-γ) := by rw [hrPow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hr.le _)

end
end PersymmetricExtremals.Finite.CosineModel
