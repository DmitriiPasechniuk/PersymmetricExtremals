import PersymmetricExtremals.Jacobi.AppendixSamplingClippedNorm

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory
noncomputable section

private theorem sampling_exterior_from_squared_bound {m : ℕ} (hm : 0<m)
    {L B : ℝ} (hL : 0≤L) (hB : 0≤B) (P : ℝ[X]) (hP : P.natDegree≤m)
    (hSup : ∀ x∈Icc (-1:ℝ) 1, |P.eval x|^2≤B)
    {x : ℝ} (hx : x∈Icc (-1-L/(m:ℝ)^2) (-1:ℝ)) :
    |P.eval x|^2≤(exp (L*(2+L)/2))^2*B := by
  have hSup' (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : |P.eval y|≤sqrt B := by
    have H := sqrt_le_sqrt (hSup y hy)
    simpa only [sqrt_sq (abs_nonneg _)] using H
  have H := appendix_sampling_exterior_polynomial_bound_nonneg hm hL (sqrt_nonneg B) P hP hSup' x hx
  have H' := pow_le_pow_left₀ (abs_nonneg _) H 2
  rwa [mul_pow,sq_sqrt hB] at H'

private theorem sampling_one_sub_cos_density {b : ℝ} (hb : 0<b) {m : ℕ} (hm : 0<m) (t : ℝ) :
    (1-cos t)^2*appendixSamplingSmoothWeight b b m t≤
      (4*(2:ℝ)^b)*appendixSamplingSmoothWeight 1 b m t := by
  let u := appendixAngularChord t
  let v := |cos (t/2)|
  let δ := 1/(m:ℝ)
  have hu₀ : 0≤u := abs_nonneg _
  have hu₁ : u≤1 := abs_sin_le_one _
  have hM : (1:ℝ)≤m := by exact_mod_cast hm
  have hδ : 0<δ := div_pos zero_lt_one (zero_lt_one.trans_le hM)
  have hδ' : δ≤1 := (div_le_one (zero_lt_one.trans_le hM)).mpr hM
  have hC := cos_two_mul' (t/2)
  rw [show 2*(t/2)=t by ring] at hC
  have hEq : 1-cos t=2*u^2 := by
    dsimp only [u,appendixAngularChord]
    rw [sq_abs]
    linarith only [hC,sin_sq_add_cos_sq (t/2)]
  have hu₄ : u^4≤u := by
    change u^3*u≤u
    exact mul_le_of_le_one_left hu₀ (pow_le_one₀ hu₀ hu₁)
  have hPow : (u+δ)^b≤(2:ℝ)^b := rpow_le_rpow (by positivity) (by linarith only [hu₁,hδ']) hb.le
  change (1-cos t)^2*((u+δ)^b*(v+δ)^b)≤(4*(2:ℝ)^b)*((u+δ)^(1:ℝ)*(v+δ)^b)
  rw [hEq,rpow_one]
  have H := mul_le_mul ((hu₄.trans (le_add_of_nonneg_right hδ.le))) hPow (by positivity) (by positivity)
  have hZ : 0≤(v+δ)^b := rpow_nonneg (add_nonneg (abs_nonneg _) hδ.le) _
  calc
    _ = (4*(u^4*(u+δ)^b))*(v+δ)^b := by ring
    _ ≤ (4*((u+δ)*(2:ℝ)^b))*(v+δ)^b := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left H (by norm_num)) hZ
    _ = _ := by ring

/-- A uniform bound in the omitted endpoint layer in terms of the regularized norm. -/
theorem appendix_sampling_weighted_exterior {b L : ℝ} (hb : 0<b) (hL : 0<L) :
    ∃ C > (0:ℝ), ∀ m : ℕ, 0<m → ∀ Q : ℝ[X], Q.natDegree<m →
      ∀ x∈Icc (-1-L/(m:ℝ)^2) (-1:ℝ),
        |Q.eval x|^2≤C*(m:ℝ)^(b+1)*
          (∫ t in (-π)..π, |Q.eval (cos t)|^2*appendixSamplingSmoothWeight 1 b m t) := by
  let E := (exp (L*(2+L)/2))^2
  have hE : 0<E := sq_pos_of_pos (exp_pos _)
  obtain ⟨K,hK,hSup⟩ := appendix_sampling_weighted_supremum hb.le (le_refl b)
  let A := 4*(2:ℝ)^b
  have hA : 0<A := by dsimp only [A]; positivity
  refine ⟨E*K*A,by positivity,?_⟩
  intro m hm Q hQ x hx
  let P := (1-X)*Q
  let I := ∫ t in (-π)..π, |Q.eval (cos t)|^2*appendixSamplingSmoothWeight 1 b m t
  let J := ∫ t in (-π)..π, |P.eval (cos t)|^2*appendixSamplingSmoothWeight b b m t
  have hIQ : Continuous (fun t => |Q.eval (cos t)|^2) := by fun_prop
  have hIP : Continuous (fun t => |P.eval (cos t)|^2) := by fun_prop
  have hI : 0≤I := intervalIntegral.integral_nonneg (by linarith only [pi_pos])
    (fun t _ => mul_nonneg (sq_nonneg _) (appendix_sampling_smooth_weight_pos 1 b hm t).le)
  have hJ : 0≤J := intervalIntegral.integral_nonneg (by linarith only [pi_pos])
    (fun t _ => mul_nonneg (sq_nonneg _) (appendix_sampling_smooth_weight_pos b b hm t).le)
  have hCompare : J≤A*I := by
    dsimp only [I,J]
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith only [pi_pos])
      ((hIP.mul (appendix_sampling_smooth_weight_continuous b b hm)).intervalIntegrable _ _)
      (((hIQ.mul (appendix_sampling_smooth_weight_continuous 1 b hm)).intervalIntegrable _ _).const_mul A)
    intro t _
    change |P.eval (cos t)|^2*appendixSamplingSmoothWeight b b m t≤
      A*(|Q.eval (cos t)|^2*appendixSamplingSmoothWeight 1 b m t)
    rw [show P.eval (cos t)=(1-cos t)*Q.eval (cos t) by simp only [P,eval_mul,eval_sub,eval_one,eval_X],
      abs_mul,mul_pow,sq_abs]
    have H := mul_le_mul_of_nonneg_right (sampling_one_sub_cos_density hb hm t) (sq_nonneg |Q.eval (cos t)|)
    exact (H.trans_eq (by dsimp only [A]; ring)).trans_eq' (by ring)
  have hDeg : P.natDegree≤m := by
    have h₀ := natDegree_mul_le (p := (1-X:ℝ[X])) (q := Q)
    change P.natDegree≤(1-X:ℝ[X]).natDegree+Q.natDegree at h₀
    have h₁ := natDegree_sub_le (1:ℝ[X]) X
    simp only [natDegree_one,natDegree_X,zero_max] at h₁
    omega
  have hM : (0:ℝ)<m := by exact_mod_cast hm
  have hB₀ : 0≤K*(m:ℝ)^(b+1)*J := by positivity
  have hExt := sampling_exterior_from_squared_bound hm hL.le hB₀ P hDeg (hSup m hm P hDeg) hx
  have hp : |Q.eval x|^2≤|P.eval x|^2 := by
    have hX : 1≤1-x := by linarith only [hx.2]
    rw [show P.eval x=(1-x)*Q.eval x by simp only [P,eval_mul,eval_sub,eval_one,eval_X],
      abs_mul,abs_of_pos (zero_lt_one.trans_le hX),mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hX)
  calc
    _ ≤ (exp (L*(2+L)/2))^2*(K*(m:ℝ)^(b+1)*J) := hp.trans hExt
    _ ≤ E*(K*(m:ℝ)^(b+1)*(A*I)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hCompare (by positivity)) hE.le
    _ = _ := by dsimp only [I]; ring

end
end PersymmetricExtremals
