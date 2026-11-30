import PersymmetricExtremals.Finite.CosineLargeAngleEnvelope

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
noncomputable section

/-- The floor-index matching, transfer product, and value recovery in the large-angle argument. -/
theorem cosine_model_oscillation_bound {γ d : ℝ} (hγ : 0<γ) (hd : 0<d) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 7≤n → ∀ m : ℕ, m≤n → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      ∀ θ∈cosineEnvelopeStrip n, 2<((m:ℝ)+1)*‖θ‖ →
      let k := ⌊1/‖θ‖⌋₊
      let p (j : ℕ) := complexModelValue n hγ hd j (Complex.cos θ)
      let α := cosineOscillationNorm θ p
      k≤m ∧ 1≤((k:ℝ)+1)*‖θ‖ ∧ (m:ℝ)*|θ.im|≤2 ∧
        α m≤C*α k ∧ α k≤C*‖θ‖^(1-γ) ∧ ‖p m‖≤C*α m/‖θ‖ := by
  obtain ⟨U,hU,hStep⟩ := cosine_model_oscillation_step hγ hd
  obtain ⟨B,hB,hInitial⟩ := cosine_oscillation_initial_bound hγ hd
  obtain ⟨a,ha,hSine⟩ := cosine_envelope_sine_lower
  let C := max (exp (2+U)) (max B (1/(2*a)))
  have hC₀ : exp (2+U)≤C := le_max_left _ _
  have hC₁ : B≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : 1/(2*a)≤C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,(exp_pos _).trans_le hC₀,?_⟩
  intro n hn m hm hRange θ hθ hLarge
  let r := ‖θ‖
  let k := ⌊1/r⌋₊
  let p (j : ℕ) := complexModelValue n hγ hd j (Complex.cos θ)
  let α := cosineOscillationNorm θ p
  have hr : 0<r := pos_of_mul_pos_right (zero_lt_two.trans hLarge)
    (by positivity : 0≤(m:ℝ)+1)
  have hθ₀ : θ≠0 := norm_pos_iff.mp hr
  have hFloor : (k:ℝ)*r≤1 := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity))
  have hk : k≤m := by
    by_contra! hc
    have hKm : (m:ℝ)+1≤k := by exact_mod_cast (Nat.succ_le_of_lt hc)
    have H := (mul_le_mul_of_nonneg_right hKm hr.le).trans hFloor
    linarith only [hLarge,H]
  have hKr : 1≤((k:ℝ)+1)*r :=
    ((div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (1/r))).le
  have hn' : (7:ℝ)≤n := by exact_mod_cast hn
  have hmLt : m<n := by
    by_contra! hc
    have he : m=n := le_antisymm hm hc
    rw [he] at hRange
    linarith only [hRange,hn']
  have hN : 0<(n:ℝ)+1 := by positivity
  have hT : (m:ℝ)*|θ.im|≤2 := by
    have hN₀ : (m:ℝ)≤n := by exact_mod_cast hm
    have hN₁ : (m:ℝ)≤(n:ℝ)+1 := by linarith only [hN₀]
    calc
      _ ≤ ((n:ℝ)+1)*(2/((n:ℝ)+1)) := mul_le_mul hN₁ hθ.2 (abs_nonneg _) hN.le
      _ = _ := by field_simp [hN.ne']
  have hα (j : ℕ) : 0≤α j := by dsimp only [α,cosineOscillationNorm]; positivity
  have hShift (j : ℕ) (hj₀ : k<j) (hj₁ : j≤m) :
      α j≤(exp |θ.im|+(U/r)/((j:ℝ)+1)^2)*α (j-1) := by
    have hjm : (j:ℝ)≤m := by exact_mod_cast hj₁
    have hR : (j:ℝ)+1≤((n:ℝ)+1)/2+2 := by linarith only [hjm,hRange]
    have H := hStep n hn θ hθ hθ₀ j (hj₁.trans_lt hmLt) (by omega) hR
    change α j≤(exp |θ.im|+U/(((j:ℝ)+1)^2*r))*α (j-1) at H
    simpa only [div_div,mul_comm r] using H
  have hIter := cosine_oscillation_growth α hα hk (abs_nonneg θ.im)
    (div_nonneg hU.le hr.le) hShift
  have hT₀ : ((m:ℝ)-(k:ℝ))*|θ.im|≤2 :=
    (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg k)) (abs_nonneg _)).trans hT
  have hT₁ : (U/r)/((k:ℝ)+1)≤U := by
    rw [div_div,mul_comm r]
    exact div_le_self hU.le hKr
  have hCmp : α m≤C*α k := hIter.trans (mul_le_mul_of_nonneg_right
    ((exp_le_exp.mpr (add_le_add hT₀ hT₁)).trans hC₀) (hα _))
  have hInit : α k≤B*r^(1-γ) := by
    by_cases h : 0<m
    · exact hInitial n m hm h hRange θ hθ hLarge
    have hm₀ : m=0 := by omega
    have hOne : 1≤n := by omega
    have hOneRange : (1:ℝ)≤((n:ℝ)+1)/2+1 := by linarith only [hn']
    have hOneLarge : 2<((1:ℝ)+1)*r := by
      rw [hm₀,Nat.cast_zero,zero_add,one_mul] at hLarge
      nlinarith only [hLarge]
    exact hInitial n 1 hOne Nat.zero_lt_one (by simpa only [Nat.cast_one] using hOneRange)
      θ hθ (by simpa only [Nat.cast_one] using hOneLarge)
  have hS : a*r≤‖Complex.sin θ‖ := hSine n hn θ hθ
  have hSin : 0<‖Complex.sin θ‖ := (mul_pos ha hr).trans_le hS
  have hVal : ‖p m‖≤α m/(2*a*r) := by
    refine (cosine_oscillation_value_bound θ p m hSin).trans
      (div_le_div_of_nonneg_left (hα _) (mul_pos (mul_pos (by norm_num) ha) hr) ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hS (by norm_num)
  refine ⟨hk,hKr,hT,hCmp,hInit.trans (mul_le_mul_of_nonneg_right hC₁ (rpow_nonneg hr.le _)),?_⟩
  calc
    _ ≤ α m/(2*a*r) := hVal
    _ = (1/(2*a))*α m/r := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ (hα _)) hr.le

end
end PersymmetricExtremals.Finite.CosineModel
