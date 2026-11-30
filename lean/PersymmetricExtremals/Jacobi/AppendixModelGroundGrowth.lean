import PersymmetricExtremals.Finite.CosineUniformGround
import PersymmetricExtremals.Jacobi.AppendixGramEntryBounds

namespace PersymmetricExtremals

open Polynomial Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

variable {β : ℝ} (hβ : -1<β) {n : ℕ}

/-- Positive normalized ground-state values are unchanged by the common affine shift. -/
theorem appendix_model_polynomial_top_value (i : Fin (n+1)) :
    (shiftedModelPolynomial hβ n i).eval ((shiftedNodes hβ n).value 0)=
      ground n (1/2) (betaRight β) (by norm_num) (betaRight_pos hβ) i := by
  let t := topNode n (1/2) (betaRight β)
  let e := epsilon β n
  have he : 0<1-e := sub_pos.mpr (epsilon_lt_one hβ)
  have hNode : (shiftedNodes hβ n).value 0=(1-e)*t+e := by
    change (1-e)*node n (1/2) (betaRight β) 0+e=_
    rw [node_zero]
  rw [shiftedModelPolynomial_eval,hNode]
  change (modelPolynomial n (1/2) (betaRight β) (by norm_num) (betaRight_pos hβ) i).eval
       (((1-e)*t+e-e)/(1-e)) = _
  rw [show ((1-e)*t+e-e)/(1-e)=t by field_simp [he.ne']; ring]
  exact modelPolynomial_top_eval (by norm_num) (betaRight_pos hβ) i

/-- Concrete model growth and a uniform bound after moving the top evaluation point. -/
theorem appendix_model_top_growth (hβ : -1<β) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ n : ℕ, ∀ j : Fin (n+1),
      (j.val:ℝ)≤((n:ℝ)+1)/2+1 →
      let u₀ := (shiftedModelPolynomial hβ n j).eval ((shiftedNodes hβ n).value 0)
      let u := (shiftedModelPolynomial hβ n j).eval ((articleNodes β hβ (n+1)).value 0)
      a*((j.val:ℝ)+1)≤u₀^2 ∧ u₀^2≤b*((j.val:ℝ)+1) ∧
      |u|≤b*sqrt ((j.val:ℝ)+1) := by
  obtain ⟨K,hK,hG,_⟩ := cosine_uniform_ground (by norm_num : (0:ℝ)<1/2) (betaRight_pos hβ)
  obtain ⟨D,hD,hδ⟩ := appendix_model_segment_difference hβ
  obtain ⟨c,_,hc,_,hWeight⟩ := appendix_cosine_and_canonical_weight_profiles hβ
  let B := max (K^2) (K+D/sqrt c)
  have hB : 0<B := (sq_pos_of_pos hK).trans_le (le_max_left _ _)
  refine ⟨(K⁻¹)^2,B,sq_pos_of_pos (inv_pos_of_pos hK),hB,?_⟩
  intro n j hj
  let S₀ := shiftedNodes hβ n
  let S := articleNodes β hβ (n+1)
  let P := shiftedModelPolynomial hβ n j
  let u₀ := P.eval (S₀.value 0)
  let u := P.eval (S.value 0)
  let q := (j.val:ℝ)+1
  let r := sqrt q
  let N := (n:ℝ)+1
  let w := appendixPolynomialWeight hβ (0:Fin (n+1))
  let s := sqrt (N*w)
  have hq : 0<q := by dsimp only [q]; positivity
  have hq₁ : 1≤q := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hr₁ : 1≤r := by simpa only [sqrt_one] using sqrt_le_sqrt hq₁
  have hN : 0<N := by dsimp only [N]; positivity
  have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hG' : K⁻¹*r≤u₀ ∧ u₀≤K*r := by
    obtain ⟨h₁,h₂⟩ := hG n j (hj.trans (by linarith))
    have hValue : u₀=ground n (1/2) (betaRight β) (by norm_num) (betaRight_pos hβ) j :=
      appendix_model_polynomial_top_value hβ j
    rw [hValue,show r=q^(1/2:ℝ) from sqrt_eq_rpow _]
    exact ⟨h₁,h₂⟩
  have hp : 0<u₀ := (mul_pos (inv_pos_of_pos hK) (sqrt_pos.mpr hq)).trans_le hG'.1
  have h₁ := pow_le_pow_left₀ (show 0≤K⁻¹*r by positivity) hG'.1 2
  have h₂ := pow_le_pow_left₀ hp.le hG'.2 2
  rw [mul_pow,sq_sqrt hq.le] at h₁ h₂
  refine ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le),?_⟩
  have hw₀ : 0<w := (Finite.spectralWeights _ (betaModelFiber hβ n)).property.1 0
  have hν : appendixNodeWeightProfile β n (0:Fin (n+1))=1/N^2 := by
    have hFar : (appendixFarIndex (0:Fin (n+1)):ℝ)=N := by simp [N,appendixFarIndex]
    simp only [appendixNodeWeightProfile,Fin.val_zero,Nat.cast_zero,zero_add,hFar]
    change (1/N)*(1/N)*(N/N)^(β+3/2)=_
    rw [div_self hN.ne',one_rpow,mul_one,←mul_div_mul_comm,mul_one,pow_two]
  have hw : c/N^2≤w := by
    have h := (hWeight n (0:Fin (n+1))).1
    rw [hν] at h
    exact h.trans_eq' (by ring)
  have hsn : sqrt c≤N*s := by
    have H : c≤(N*s)^2 := by
      rw [mul_pow,show s^2=N*w from sq_sqrt (mul_nonneg hN.le hw₀.le)]
      have hx := (div_le_iff₀ (sq_pos_of_pos hN)).mp hw
      calc
        _ ≤ w*N^2 := hx
        _ ≤ N*(w*N^2) := le_mul_of_one_le_left (by positivity) hN₁
        _ = _ := by ring
    exact (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp (by rw [sq_sqrt hc.le]; exact H)
  have hDist : |u-u₀|≤D/sqrt c := by
    have h := hδ n j hj (0:Fin (n+1))
    have hFar : (appendixFarIndex (0:Fin (n+1)):ℝ)=N := by simp [N,appendixFarIndex]
    have hNear : (appendixPairEdgeIndex (0:Fin (n+1)):ℝ)=1 := by
      simp [appendixPairEdgeIndex,appendixFarIndex]
    rw [hFar,hNear,one_mul] at h
    change |s*u-s*u₀|≤D/N at h
    rw [←mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)] at h
    apply (le_div_iff₀ (sqrt_pos.mpr hc)).mpr
    calc
      _ ≤ |u-u₀| * (N*s) := mul_le_mul_of_nonneg_left hsn (abs_nonneg _)
      _ = (s*|u-u₀|)*N := by ring
      _ ≤ _ := (le_div_iff₀ hN).mp h
  calc
    |u| ≤ |u-u₀|+|u₀| := by
      have H := abs_add_le (u-u₀) u₀
      rwa [sub_add_cancel] at H
    _ ≤ D/sqrt c+K*r := add_le_add hDist (by rw [abs_of_pos hp]; exact hG'.2)
    _ ≤ (K+D/sqrt c)*r := by
      have H := le_mul_of_one_le_right (show 0≤D/sqrt c by positivity) hr₁
      linarith only [H]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)

end
end PersymmetricExtremals
