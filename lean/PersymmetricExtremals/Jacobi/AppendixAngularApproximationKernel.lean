import PersymmetricExtremals.Jacobi.AppendixAngularAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

namespace PersymmetricExtremals

open Polynomial Real Set
noncomputable section

/-- The degree-(m-1) polynomial giving the Fejér kernel under cosine substitution. -/
def appendixFejerPolynomial (m : ℕ) : ℝ[X] :=
  (Chebyshev.T ℝ (m:ℤ)-1) /ₘ (X-C (1:ℝ))

theorem appendix_fejer_factor (m : ℕ) :
    (X-C (1:ℝ))*appendixFejerPolynomial m=Chebyshev.T ℝ (m:ℤ)-1 := by
  let P := Chebyshev.T ℝ (m:ℤ)-1
  have hD : (X-C (1:ℝ))∣P := dvd_iff_isRoot.mpr (by
    change P.eval 1=0
    simp only [P,eval_sub,Chebyshev.T_eval_one,eval_one,sub_self])
  have hR : P %ₘ (X-C (1:ℝ))=0 :=
    (modByMonic_eq_zero_iff_dvd (monic_X_sub_C (1:ℝ))).mpr hD
  have h := modByMonic_add_div P (X-C (1:ℝ))
  rwa [hR,zero_add] at h

theorem appendix_fejer_degree (m : ℕ) :
    (appendixFejerPolynomial m).natDegree≤m-1 := by
  unfold appendixFejerPolynomial
  rw [natDegree_divByMonic _ (monic_X_sub_C (1:ℝ)),natDegree_X_sub_C]
  apply Nat.sub_le_sub_right
  exact (natDegree_sub_le _ _).trans (by rw [Chebyshev.natDegree_T,Int.natAbs_natCast,natDegree_one,max_eq_left (Nat.zero_le m)])

theorem appendix_fejer_at_one (m : ℕ) :
    (appendixFejerPolynomial m).eval 1=(m:ℝ)^2 := by
  have h := congrArg (fun p : ℝ[X] => p.derivative.eval 1) (appendix_fejer_factor m)
  simpa only [derivative_mul,derivative_X_sub_C,one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,
    sub_self,zero_mul,add_zero,derivative_sub,derivative_X,derivative_C,derivative_one,
    eval_zero,sub_zero,Chebyshev.derivative_T_eval_one,
    Int.cast_natCast] using h

theorem appendix_fejer_eval_cos {m : ℕ} {t : ℝ} (ht : sin (t/2)≠0) :
    (appendixFejerPolynomial m).eval (cos t)=
      (sin ((m:ℝ)*t/2)/sin (t/2))^2 := by
  have h := congrArg (fun p : ℝ[X] => p.eval (cos t)) (appendix_fejer_factor m)
  simp only [eval_mul,eval_sub,eval_C,eval_X,eval_one,Chebyshev.T_real_cos,Int.cast_natCast] at h
  have hT (u : ℝ) : cos u-1= -2*(sin (u/2))^2 := by
    have H := Real.cos_two_mul' (u/2)
    rw [show 2*(u/2)=u by ring] at H
    linarith only [H,sin_sq_add_cos_sq (u/2)]
  rw [hT,hT] at h
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero _ ht)).mpr
  nlinarith only [h]

private theorem abs_sin_nat_mul_le (m : ℕ) (t : ℝ) : |sin ((m:ℝ)*t)|≤(m:ℝ)*|sin t| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add]
    calc
      _ ≤ |sin ((m:ℝ)*t)*cos t|+|cos ((m:ℝ)*t)*sin t| := abs_add_le _ _
      _ = |sin ((m:ℝ)*t)| * |cos t|+|cos ((m:ℝ)*t)| * |sin t| := by rw [abs_mul,abs_mul]
      _ ≤ ((m:ℝ)*|sin t|)*1+1*|sin t| := add_le_add
        (mul_le_mul ih (abs_cos_le_one t) (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _))
      _ = _ := by ring

private theorem appendix_abs_sin_half_bounds {t : ℝ} (ht : |t|≤π) :
    |t|/π≤|sin (t/2)| ∧ |sin (t/2)|≤|t|/2 := by
  have hAbs : |sin (t/2)|=sin (|t|/2) := by
    by_cases h : 0≤t
    · rw [abs_of_nonneg h,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (div_nonneg h (by norm_num))
        (by linarith only [ht,pi_pos,abs_of_nonneg h]))]
    · have hneg : t≤0 := le_of_not_ge h
      have hPos : 0≤sin ((-t)/2) :=
        sin_nonneg_of_nonneg_of_le_pi (div_nonneg (neg_nonneg.mpr hneg) (by norm_num))
          (by linarith only [ht,pi_pos,abs_of_nonpos hneg])
      rw [abs_of_nonpos hneg,show t/2= -((-t)/2) by ring,sin_neg,abs_neg,abs_of_nonneg hPos]
  rw [hAbs]
  constructor
  · have H := mul_le_sin (x := |t|/2) (by positivity) (by linarith only [ht])
    exact (by ring : |t|/π=2/π*(|t|/2)).trans_le H
  · exact sin_le (by positivity)

/-- The kernel is positive, peaked at scale (1/m), and has a quadratic tail. -/
theorem appendix_fejer_bounds (m : ℕ) (hm : 0<m) {t : ℝ} (ht : |t|≤π) :
    let F := (appendixFejerPolynomial m).eval (cos t)
    0≤F ∧ F≤(m:ℝ)^2 ∧
      (|t|≤1/(m:ℝ) → ((2:ℝ)*(m:ℝ)/π)^2≤F) ∧
      (t≠0 → F≤π^2/t^2) := by
  let F := (appendixFejerPolynomial m).eval (cos t)
  have hM : 0<(m:ℝ) := by exact_mod_cast hm
  change 0≤F ∧ F≤(m:ℝ)^2 ∧ (|t|≤1/(m:ℝ) → (2*(m:ℝ)/π)^2≤F) ∧
    (t≠0 → F≤π^2/t^2)
  by_cases h0 : t=0
  · subst t
    have hF : F=(m:ℝ)^2 := by dsimp only [F]; rw [cos_zero,appendix_fejer_at_one]
    rw [hF]
    refine ⟨sq_nonneg _,le_rfl,fun _ => ?_,fun H => (H rfl).elim⟩
    apply pow_le_pow_left₀ (by positivity)
    exact (div_le_iff₀ pi_pos).mpr
      ((mul_le_mul_of_nonneg_right (show (2:ℝ)≤π by linarith only [pi_gt_three]) hM.le).trans_eq (mul_comm _ _))
  obtain ⟨hL,hU⟩ := appendix_abs_sin_half_bounds ht
  let s := |sin (t/2)|
  let y := |sin ((m:ℝ)*t/2)|
  have hs : 0<s := (div_pos (abs_pos.mpr h0) pi_pos).trans_le hL
  have hF : F=(y/s)^2 := by
    have hsin : sin (t/2)≠0 := abs_pos.mp hs
    rw [show F=(sin ((m:ℝ)*t/2)/sin (t/2))^2 from appendix_fejer_eval_cos hsin]
    dsimp only [y,s]
    rw [←abs_div,sq_abs]
  rw [hF]
  have hy : y≤(m:ℝ)*s := by
    dsimp only [y,s]
    rw [show (m:ℝ)*t/2=(m:ℝ)*(t/2) by ring]
    exact abs_sin_nat_mul_le m (t/2)
  have hy₀ : 0≤y := abs_nonneg _
  refine ⟨sq_nonneg _,pow_le_pow_left₀ (div_nonneg hy₀ hs.le) ((div_le_iff₀ hs).mpr hy) 2,?_,fun _ => ?_⟩
  · intro hSmall
    have H : |(m:ℝ)*t|≤π := by
      rw [abs_mul,abs_of_pos hM]
      have H := (le_div_iff₀ hM).mp hSmall
      nlinarith only [H,pi_gt_three]
    have hY : ((m:ℝ)*|t|)/π≤y := by
      have h := (appendix_abs_sin_half_bounds H).1
      rw [abs_mul,abs_of_pos hM] at h
      exact h
    apply pow_le_pow_left₀ (by positivity)
    apply (le_div_iff₀ hs).mpr
    calc
      _ ≤ (2*(m:ℝ)/π)*(|t|/2) := mul_le_mul_of_nonneg_left hU (by positivity)
      _ = _ := by ring
      _ ≤ _ := hY
  · have h1 : y≤1 := abs_sin_le_one _
    have hT : y/s≤π/|t| := by
      calc
        _ ≤ 1/s := div_le_div_of_nonneg_right h1 hs.le
        _ ≤ 1/(|t|/π) := div_le_div_of_nonneg_left zero_le_one (div_pos (abs_pos.mpr h0) pi_pos) hL
        _ = _ := by rw [one_div,inv_div]
    exact (pow_le_pow_left₀ (div_nonneg hy₀ hs.le) hT 2).trans_eq (by rw [div_pow,sq_abs])

/-- A positive power kernel at angular scale (1/m), with algebraic degree (r(m-1)). -/
def appendixFejerPowerPolynomial (m r : ℕ) : ℝ[X] :=
  C ((m:ℝ)/((m:ℝ)^2)^r)*(appendixFejerPolynomial m)^r

theorem appendix_fejer_power_degree (m r : ℕ) :
    (appendixFejerPowerPolynomial m r).natDegree≤r*(m-1) := by
  unfold appendixFejerPowerPolynomial
  refine (natDegree_mul_le ..).trans ?_
  rw [natDegree_C,zero_add,natDegree_pow]
  exact Nat.mul_le_mul_left r (appendix_fejer_degree m)

theorem appendix_fejer_power_value (m r : ℕ) (t : ℝ) :
    (appendixFejerPowerPolynomial m r).eval (cos t)=
      (m:ℝ)*((appendixFejerPolynomial m).eval (cos t)/(m:ℝ)^2)^r := by
  unfold appendixFejerPowerPolynomial
  rw [eval_mul,eval_C,eval_pow,div_pow]
  ring

theorem appendix_fejer_power_bounds (m r : ℕ) (hm : 0<m) {t : ℝ} (ht : |t|≤π) :
    let K := (appendixFejerPowerPolynomial m r).eval (cos t)
    0≤K ∧ K≤(m:ℝ) ∧
      (|t|≤1/(m:ℝ) → (m:ℝ)*((2/π)^2)^r≤K) ∧
      (t≠0 → K≤(m:ℝ)*(π/((m:ℝ)*|t|))^(2*r)) := by
  let M := (m:ℝ)
  let F := (appendixFejerPolynomial m).eval (cos t)
  have hM : 0<M := by dsimp only [M]; exact_mod_cast hm
  have hM₂ : 0<M^2 := sq_pos_of_pos hM
  obtain ⟨hF,hU,hNear,hFar⟩ := appendix_fejer_bounds m hm ht
  rw [appendix_fejer_power_value]
  have hNorm : 0≤F/M^2 := div_nonneg hF hM₂.le
  refine ⟨mul_nonneg hM.le (pow_nonneg hNorm _),?_,?_,?_⟩
  · have H : (F/M^2)^r≤1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hNorm ((div_le_one hM₂).mpr hU) r
    exact mul_le_of_le_one_right hM.le H
  · intro h
    have H : (2/π)^2≤F/M^2 := by
      apply (le_div_iff₀ hM₂).mpr
      change _≤F
      exact (show (2/π)^2*M^2=(2*M/π)^2 by ring).le.trans (hNear h)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) H r) hM.le
  · intro h
    have H : F/M^2≤(π/(M * |t|))^2 := by
      calc
        _ ≤ (π^2/t^2)/M^2 := div_le_div_of_nonneg_right (hFar h) hM₂.le
        _ = _ := by rw [div_pow,mul_pow,sq_abs]; ring
    have H' := pow_le_pow_left₀ hNorm H r
    rw [←pow_mul] at H'
    exact mul_le_mul_of_nonneg_left H' hM.le

end
end PersymmetricExtremals
