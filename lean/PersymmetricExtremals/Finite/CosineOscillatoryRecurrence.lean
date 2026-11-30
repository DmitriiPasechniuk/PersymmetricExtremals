import PersymmetricExtremals.Finite.CosineLargeAngleSine

namespace PersymmetricExtremals.Finite.CosineModel

open Real
noncomputable section

def cosinePhasePlus (θ : ℂ) : ℂ := Complex.exp (θ*Complex.I)

def cosinePhaseMinus (θ : ℂ) : ℂ := Complex.exp (-θ*Complex.I)

def cosineOscillationPlus (θ : ℂ) (p : ℕ → ℂ) (j : ℕ) : ℂ := p (j+1)-cosinePhasePlus θ*p j

def cosineOscillationMinus (θ : ℂ) (p : ℕ → ℂ) (j : ℕ) : ℂ := p (j+1)-cosinePhaseMinus θ*p j

def cosineOscillationNorm (θ : ℂ) (p : ℕ → ℂ) (j : ℕ) : ℝ :=
  ‖cosineOscillationPlus θ p j‖+‖cosineOscillationMinus θ p j‖

theorem cosine_phase_norms (θ : ℂ) :
    ‖cosinePhasePlus θ‖≤exp |θ.im| ∧ ‖cosinePhaseMinus θ‖≤exp |θ.im| := by
  dsimp only [cosinePhasePlus,cosinePhaseMinus]
  rw [Complex.norm_exp,Complex.norm_exp,Complex.mul_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,mul_zero,mul_one,zero_sub,zero_sub,Complex.neg_im,neg_neg]
  exact ⟨exp_le_exp.mpr (neg_le_abs _),exp_le_exp.mpr (le_abs_self _)⟩

theorem cosine_phase_sum (θ : ℂ) : cosinePhasePlus θ+cosinePhaseMinus θ=2*Complex.cos θ := by
  dsimp only [cosinePhasePlus,cosinePhaseMinus,Complex.cos]
  ring

theorem cosine_phase_difference (θ : ℂ) :
    cosinePhasePlus θ-cosinePhaseMinus θ=(2*Complex.I)*Complex.sin θ := by
  unfold cosinePhasePlus cosinePhaseMinus Complex.sin
  have h : Complex.I^2=(-1:ℂ) := by rw [pow_two,Complex.I_mul_I]
  linear_combination -(Complex.exp (-θ*Complex.I)-Complex.exp (θ*Complex.I))*h

theorem cosine_phase_inverse (θ : ℂ) : cosinePhasePlus θ*cosinePhaseMinus θ=1 := by
  dsimp only [cosinePhasePlus,cosinePhaseMinus]
  rw [← Complex.exp_add,show θ*Complex.I+(-θ)*Complex.I=0 by ring,Complex.exp_zero]

theorem cosine_oscillation_step {θ : ℂ} {p : ℕ → ℂ} {j : ℕ} (hj : 1≤j) {r : ℂ}
    (h : p (j+1)=2*Complex.cos θ*p j-p (j-1)+r) :
    cosineOscillationPlus θ p j=cosinePhaseMinus θ*cosineOscillationPlus θ p (j-1)+r ∧
      cosineOscillationMinus θ p j=cosinePhasePlus θ*cosineOscillationMinus θ p (j-1)+r := by
  dsimp only [cosineOscillationPlus,cosineOscillationMinus]
  rw [Nat.sub_add_cancel hj,h,← cosine_phase_sum θ]
  exact ⟨by linear_combination p (j-1)*cosine_phase_inverse θ,
    by linear_combination p (j-1)*cosine_phase_inverse θ⟩

theorem cosine_oscillation_recovers_values (θ : ℂ) (p : ℕ → ℂ) (j : ℕ) :
    (2*Complex.I)*Complex.sin θ*p j=cosineOscillationMinus θ p j-cosineOscillationPlus θ p j ∧
    p (j+1)=cosineOscillationPlus θ p j+cosinePhasePlus θ*p j := by
  dsimp only [cosineOscillationPlus,cosineOscillationMinus]
  rw [← cosine_phase_difference θ]
  exact ⟨by ring,by ring⟩

theorem cosine_oscillation_norm_step {θ : ℂ} {p : ℕ → ℂ} {j : ℕ} (hj : 1≤j) {r : ℂ}
    (h : p (j+1)=2*Complex.cos θ*p j-p (j-1)+r) :
    cosineOscillationNorm θ p j≤exp |θ.im| * cosineOscillationNorm θ p (j-1)+2*‖r‖ := by
  obtain ⟨hP,hM⟩ := cosine_oscillation_step hj h
  obtain ⟨hPN,hMN⟩ := cosine_phase_norms θ
  have hplus : ‖cosineOscillationPlus θ p j‖≤exp |θ.im| * ‖cosineOscillationPlus θ p (j-1)‖+‖r‖ := by
    rw [hP]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hMN (norm_nonneg _)) le_rfl
  have hminus : ‖cosineOscillationMinus θ p j‖≤exp |θ.im| * ‖cosineOscillationMinus θ p (j-1)‖+‖r‖ := by
    rw [hM]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hPN (norm_nonneg _)) le_rfl
  dsimp only [cosineOscillationNorm]
  exact (add_le_add hplus hminus).trans_eq (by ring)

theorem cosine_oscillation_value_bound (θ : ℂ) (p : ℕ → ℂ) (j : ℕ)
    (hSin : 0<‖Complex.sin θ‖) :
    ‖p j‖≤cosineOscillationNorm θ p j/(2*‖Complex.sin θ‖) := by
  have hNorm : ‖(2*Complex.I)*Complex.sin θ*p j‖=2*‖Complex.sin θ‖*‖p j‖ := by
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,show ‖(2:ℂ)‖=2 by norm_num]
  have H := congrArg norm (cosine_oscillation_recovers_values θ p j).1
  rw [hNorm] at H
  apply (le_div_iff₀ (mul_pos (by norm_num) hSin)).mpr
  rw [mul_comm ‖p j‖,H]
  exact (norm_sub_le _ _).trans_eq (by unfold cosineOscillationNorm; ring)

end
end PersymmetricExtremals.Finite.CosineModel
