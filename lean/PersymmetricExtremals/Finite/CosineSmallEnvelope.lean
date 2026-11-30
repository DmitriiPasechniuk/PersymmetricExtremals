import PersymmetricExtremals.Finite.CosineEnvelopeAngles
import PersymmetricExtremals.Finite.CosineVolterraSmallPolynomials

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set Chains
noncomputable section

variable {γ d : ℝ}

/-- The envelope on the two small-angle ranges of Lemma A.8. -/
theorem cosine_small_angle_envelope (hγ : 0<γ) (hd : 0<d) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ m≤n, (m:ℝ)≤((n:ℝ)+1)/2+1 →
      ∀ θ∈cosineEnvelopeStrip n,
      ‖θ‖≤8/((n:ℝ)+1) ∨ ((m:ℝ)+1)*‖θ‖≤2 →
      let p := complexModelValue n hγ hd m (Complex.cos θ)
      ‖p‖≤C*((m:ℝ)+1)^γ ∧ (θ≠0 → ‖p‖≤C*‖θ‖^(-γ)) := by
  obtain ⟨B,_,hBudget⟩ := cosine_envelope_small_budget hγ hd
  obtain ⟨A,hA,hPoly⟩ := cosine_volterra_small_polynomials hγ hd B
  obtain ⟨G,hG,hGround,_⟩ := cosine_uniform_ground hγ hd
  let C := A*G*max 1 ((8:ℝ)^γ)
  have hC : 0<C := mul_pos (mul_pos hA hG) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨C,hC,?_⟩
  intro n m hm hRange θ hθ hs
  dsimp only
  let M := (m:ℝ)+1
  let N := (n:ℝ)+1
  let u := complexModelValue n hγ hd m (topNode n γ d:ℂ)
  let p := complexModelValue n hγ hd m (Complex.cos θ)
  let i : Fin (n+1) := ⟨m,Nat.lt_succ_of_le hm⟩
  have hRange' : (m:ℝ)≤((n:ℝ)+1)/2+2 := hRange.trans (by linarith)
  have hU : ‖u‖≤G*M^γ := by
    have hVal : u=(ground n γ d hγ hd i:ℂ) := complexModelValue_top hγ hd i
    have hPos : 0<ground n γ d hγ hd i := groundState_pos (model n γ d hγ hd) (model_irreducible hγ hd) i
    rw [hVal,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hPos]
    exact (hGround n i hRange').2
  have hP : ‖p‖≤A*G*M^γ := by
    have h := (hPoly n m hm hRange' (Complex.cos θ) (hBudget n m hm θ hθ hs)).1 m le_rfl
    exact h.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hU hA.le)
  have hMN : M≤N := by
    dsimp only [M,N]
    exact_mod_cast Nat.succ_le_succ hm
  have hN : 0<N := by dsimp only [N]; positivity
  have hAng : M*‖θ‖≤8 := by
    rcases hs with h|h
    · calc
        _ ≤ N*(8/N) := mul_le_mul hMN h (norm_nonneg _) hN.le
        _ = _ := by field_simp [hN.ne']
    · exact h.trans (by norm_num)
  change ‖p‖≤C*M^γ ∧ (θ≠0 → ‖p‖≤C*‖θ‖^(-γ))
  constructor
  · refine hP.trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (by positivity) _))
    exact le_mul_of_one_le_right (mul_nonneg hA.le hG.le) (le_max_left _ _)
  · intro hz
    have hr : 0<‖θ‖ := norm_pos_iff.mpr hz
    have hpow : M^γ≤(8:ℝ)^γ*‖θ‖^(-γ) := by
      rw [rpow_neg hr.le,← div_eq_mul_inv]
      apply (le_div_iff₀ (rpow_pos_of_pos hr _)).mpr
      rw [← mul_rpow (by positivity : 0≤M) hr.le]
      exact rpow_le_rpow (by positivity) hAng hγ.le
    calc
      _ ≤ A*G*M^γ := hP
      _ ≤ A*G*((8:ℝ)^γ*‖θ‖^(-γ)) := mul_le_mul_of_nonneg_left hpow (mul_nonneg hA.le hG.le)
      _ = (A*G*(8:ℝ)^γ)*‖θ‖^(-γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hA.le hG.le)) (rpow_nonneg hr.le _)

end
end PersymmetricExtremals.Finite.CosineModel
