import PersymmetricExtremals.Finite.CosineOscillatoryRecurrence
import PersymmetricExtremals.Finite.CosineRecurrenceResidual

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
noncomputable section

variable {γ d : ℝ}

theorem cosine_phase_cos_norm (θ : ℂ) : ‖Complex.cos θ‖≤exp |θ.im| := by
  obtain ⟨hP,hM⟩ := cosine_phase_norms θ
  change ‖(cosinePhasePlus θ+cosinePhaseMinus θ)/2‖≤_
  rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
  calc
    _ ≤ (‖cosinePhasePlus θ‖+‖cosinePhaseMinus θ‖)/2 :=
      div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ (exp |θ.im|+exp |θ.im|)/2 := div_le_div_of_nonneg_right (add_le_add hP hM) (by norm_num)
    _ = _ := by ring

theorem cosine_envelope_im_norm {n : ℕ} {θ : ℂ} (hθ : θ∈cosineEnvelopeStrip n) : |θ.im|≤2 := by
  exact hθ.2.trans (div_le_self (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg n)))

private theorem cosine_oscillation_pair_bound (θ : ℂ) (p : ℕ → ℂ) (j : ℕ) {a R E : ℝ}
    (ha : 0<a) (hθ : θ≠0) (hSin : a*‖θ‖≤‖Complex.sin θ‖) (hR : ‖θ‖≤R)
    (hE : ‖cosinePhasePlus θ‖≤E) :
    ‖p (j+1)‖+‖p j‖≤(R+(E+1)/(2*a))*cosineOscillationNorm θ p j/‖θ‖ := by
  let α := cosineOscillationNorm θ p j
  let r := ‖θ‖
  have hα : 0≤α := by dsimp only [α,cosineOscillationNorm]; positivity
  have hr : 0<r := norm_pos_iff.mpr hθ
  have he : 0≤E := (norm_nonneg _).trans hE
  have hl : 0<a*r := mul_pos ha hr
  have hS₀ : 0<‖Complex.sin θ‖ := hl.trans_le hSin
  have hm : ‖p j‖≤α/(2*a*r) := by
    refine (cosine_oscillation_value_bound θ p j hS₀).trans
      (div_le_div_of_nonneg_left hα (mul_pos (mul_pos (by norm_num) ha) hr) ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hSin (by norm_num)
  have hNext : ‖p (j+1)‖≤α+E*(α/(2*a*r)) := by
    rw [(cosine_oscillation_recovers_values θ p j).2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add (le_add_of_nonneg_right (norm_nonneg _))
      (mul_le_mul hE hm (norm_nonneg _) he)
  have hαR : α≤R*α/r := by
    apply (le_div_iff₀ hr).mpr
    rw [mul_comm α r]
    exact mul_le_mul_of_nonneg_right hR hα
  calc
    _ ≤ (α+E*(α/(2*a*r)))+α/(2*a*r) := add_le_add hNext hm
    _ = α+((E+1)/(2*a))*α/r := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ R*α/r+((E+1)/(2*a))*α/r := add_le_add hαR le_rfl
    _ = _ := by ring

/-- The large-angle step for the cosine comparison polynomial at `cos θ`. -/
theorem cosine_model_oscillation_step (hγ : 0<γ) (hd : 0<d) :
    ∃ U > (0:ℝ), ∀ n : ℕ, 7≤n → ∀ θ∈cosineEnvelopeStrip n, θ≠0 →
      ∀ j<n, 1≤j → ((j:ℝ)+1)≤((n:ℝ)+1)/2+2 →
      let p (k : ℕ) := complexModelValue n hγ hd k (Complex.cos θ)
      cosineOscillationNorm θ p j≤(exp |θ.im|+U/(((j:ℝ)+1)^2*‖θ‖))*
        cosineOscillationNorm θ p (j-1) := by
  obtain ⟨a,ha,hSine⟩ := cosine_envelope_sine_lower
  obtain ⟨K,hK,hResidual⟩ := cosine_recurrence_residual_bound hγ hd (R := exp 2) (exp_pos _).le
  let P := π+4+(exp 2+1)/(2*a)
  let U := 2*K*P
  have hP : 0<P := by dsimp only [P]; positivity
  refine ⟨U,by dsimp only [U]; positivity,?_⟩
  intro n hn θ hθ hθ₀ j hj hj₀ hRange
  dsimp only
  let p (k : ℕ) := complexModelValue n hγ hd k (Complex.cos θ)
  let α := cosineOscillationNorm θ p
  let r := cosineRecurrenceResidual n hγ hd j (Complex.cos θ)
  have hphase : exp |θ.im|≤exp 2 := exp_le_exp.mpr (cosine_envelope_im_norm hθ)
  have hpair := cosine_oscillation_pair_bound θ p (j-1) ha hθ₀ (hSine n hn θ hθ)
    (cosine_envelope_norm_le hθ) ((cosine_phase_norms θ).1.trans hphase)
  rw [Nat.sub_add_cancel hj₀] at hpair
  have hR₀ : ‖r‖≤K/((j:ℝ)+1)^2*(‖p j‖+‖p (j-1)‖) :=
    hResidual n j hj hj₀ hRange (Complex.cos θ) ((cosine_phase_cos_norm θ).trans hphase)
  have hR₁ : ‖r‖≤K*P/(((j:ℝ)+1)^2*‖θ‖)*α (j-1) := by
    refine hR₀.trans ?_
    change K/((j:ℝ)+1)^2*(‖p j‖+‖p (j-1)‖)≤_
    calc
      _ ≤ K/((j:ℝ)+1)^2*(P*α (j-1)/‖θ‖) := mul_le_mul_of_nonneg_left hpair (by positivity)
      _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have hRec : p (j+1)=2*Complex.cos θ*p j-p (j-1)+r := by
    dsimp only [r,cosineRecurrenceResidual,p]
    ring
  change α j≤(exp |θ.im|+U/(((j:ℝ)+1)^2*‖θ‖))*α (j-1)
  calc
    _ ≤ exp |θ.im| * α (j-1)+2*‖r‖ := cosine_oscillation_norm_step hj₀ hRec
    _ ≤ exp |θ.im| * α (j-1)+2*(K*P/(((j:ℝ)+1)^2*‖θ‖)*α (j-1)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hR₁ (by norm_num))
    _ = _ := by dsimp only [U]; ring

end
end PersymmetricExtremals.Finite.CosineModel
