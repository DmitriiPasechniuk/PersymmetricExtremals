import PersymmetricExtremals.Jacobi.AppendixAngularReproducingKernel
import PersymmetricExtremals.Jacobi.AppendixAngularKernelMass

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory
noncomputable section

/-- A periodic angular separation, given by the sine of the half-angle. -/
def appendixAngularChord (t : ℝ) : ℝ := |sin (t/2)|

theorem appendix_angular_chord_periodic : Function.Periodic appendixAngularChord (2*π) := by
  intro t
  unfold appendixAngularChord
  rw [show (t+2*π)/2=t/2+π by ring,sin_add_pi,abs_neg]

theorem appendix_angular_chord_even : Function.Even appendixAngularChord := by
  intro t
  unfold appendixAngularChord
  rw [neg_div,sin_neg,abs_neg]

theorem appendix_angular_chord_le_abs (t : ℝ) : appendixAngularChord t≤|t|/2 := by
  unfold appendixAngularChord
  exact (abs_sin_le_abs (x := t/2)).trans_eq (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)])

theorem appendix_abs_le_angular_chord {t : ℝ} (ht : |t|≤π) : |t|/π≤appendixAngularChord t := by
  have h : appendixAngularChord t=sin (|t|/2) := by
    unfold appendixAngularChord
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi
        (by linarith only [h]) (by linarith only [ht,abs_of_nonneg h,pi_pos]))]
    · rw [abs_of_nonpos h,show t/2= -((-t)/2) by ring,sin_neg,abs_neg,
        abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith only [h])
          (by linarith only [ht,abs_of_nonpos h,pi_pos]))]
  rw [h,show |t|/π=2/π*(|t|/2) by ring]
  exact mul_le_sin (by positivity) (by linarith only [ht])

theorem appendix_angular_chord_add (u v : ℝ) :
    appendixAngularChord (u+v)≤appendixAngularChord u+appendixAngularChord v := by
  unfold appendixAngularChord
  rw [add_div,sin_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add
    (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

/-- The continuous positive tail envelope used for the weighted reproducing kernel. -/
def appendixSamplingEnvelope (m r : ℕ) (t : ℝ) : ℝ :=
  (m:ℝ)/(1+(m:ℝ)*appendixAngularChord t)^(2*r)

private theorem power_tail_envelope (r : ℕ) {y z : ℝ} (hy : 0≤y) (hz : 0≤z)
    (h₁ : z≤1) (h₂ : 0<y → z≤1/y^(2*r)) :
    z≤(2:ℝ)^(2*r)/(1+y)^(2*r) := by
  have hP : 0<(1+y)^(2*r) := by positivity
  apply (le_div_iff₀ hP).mpr
  rcases le_or_gt y 1 with h|h
  · exact (mul_le_of_le_one_left hP.le h₁).trans
      (pow_le_pow_left₀ (by positivity) (by linarith only [h] : 1+y≤2) _)
  · have hy' : 0<y := zero_lt_one.trans h
    have hP' : 0<y^(2*r) := by positivity
    have H := mul_le_mul_of_nonneg_right (h₂ hy')
      (pow_nonneg (by positivity : (0:ℝ)≤2*y) (2*r))
    calc
      z*(1+y)^(2*r) ≤ z*(2*y)^(2*r) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [h]) _) hz
      _ ≤ (1/y^(2*r))*(2*y)^(2*r) := H
      _ = _ := by rw [mul_pow]; field_simp [hP'.ne']

/-- A normalized algebraic Fejér envelope of the required scale and degree. -/
def appendixSamplingFejerEnvelope (m r : ℕ) : ℝ[X] :=
  C ((m:ℝ)⁻¹)*appendixFejerPowerPolynomial m r

private theorem fejer_polynomial_global (m : ℕ) (t : ℝ) :
    let F := (appendixFejerPolynomial m).eval (cos t)
    0≤F ∧ F≤(m:ℝ)^2 ∧ (0<appendixAngularChord t → F≤1/(appendixAngularChord t)^2) := by
  let F := (appendixFejerPolynomial m).eval (cos t)
  change 0≤F ∧ F≤(m:ℝ)^2 ∧ (0<appendixAngularChord t → F≤1/(appendixAngularChord t)^2)
  by_cases ht : sin (t/2)=0
  · obtain ⟨j,hj⟩ := sin_eq_zero_iff.mp ht
    have hT : t=(j:ℝ)*(2*π) := by linarith only [hj]
    have hF : F=(m:ℝ)^2 := by dsimp only [F]; rw [hT,cos_int_mul_two_pi,appendix_fejer_at_one]
    rw [hF]
    refine ⟨sq_nonneg _,le_rfl,?_⟩
    intro h
    simp only [appendixAngularChord,ht,abs_zero,lt_irrefl] at h
  have hF : F=(|sin ((m:ℝ)*t/2)| / |sin (t/2)|)^2 := by
    change (appendixFejerPolynomial m).eval (cos t)=_
    rw [appendix_fejer_eval_cos ht,←abs_div,sq_abs]
  have hS : 0 < |sin (t/2)| := abs_pos.mpr ht
  have hMul (k : ℕ) : |sin ((k:ℝ)*(t/2))|≤(k:ℝ)*|sin (t/2)| := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [Nat.cast_succ,add_mul,one_mul,sin_add]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      calc
        _ ≤ |sin ((k:ℝ)*(t/2))| * 1+1*|sin (t/2)| := add_le_add
          (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _))
        _ ≤ _ := by rw [mul_one,one_mul,add_mul,one_mul]; exact add_le_add hk le_rfl
  rw [hF]
  refine ⟨sq_nonneg _,?_,?_⟩
  · apply pow_le_pow_left₀ (by positivity)
    apply (div_le_iff₀ hS).mpr
    rw [show (m:ℝ)*t/2=(m:ℝ)*(t/2) by ring]
    exact hMul m
  · intro _
    change _≤1/|sin (t/2)|^2
    calc
      _ ≤ (1/|sin (t/2)|)^2 := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (abs_sin_le_one _) hS.le) 2
      _ = _ := by rw [div_pow,one_pow]

theorem appendix_sampling_fejer_envelope_one (m r : ℕ) (hm : 0<m) :
    (appendixSamplingFejerEnvelope m r).eval 1=1 := by
  have hM : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  rw [←cos_zero,appendixSamplingFejerEnvelope,eval_mul,eval_C,appendix_fejer_power_value,
    cos_zero,appendix_fejer_at_one,div_self (pow_ne_zero _ hM),one_pow,mul_one,inv_mul_cancel₀ hM]

theorem appendix_sampling_fejer_envelope_degree (m r : ℕ) :
    (appendixSamplingFejerEnvelope m r).natDegree≤r*(m-1) :=
  (natDegree_C_mul_le _ _).trans (appendix_fejer_power_degree m r)

theorem appendix_sampling_fejer_envelope_decay (m r : ℕ) (hm : 0<m) (t : ℝ) :
    let E := appendixSamplingFejerEnvelope m r
    let z := E.eval (cos t)
    0≤z ∧ z≤(2:ℝ)^(2*r)/(1+(m:ℝ)*appendixAngularChord t)^(2*r) := by
  let M := (m:ℝ)
  let F := (appendixFejerPolynomial m).eval (cos t)
  let y := M*appendixAngularChord t
  have hM : 0<M := by dsimp only [M]; exact_mod_cast hm
  have hM' : 0<M^2 := sq_pos_of_pos hM
  obtain ⟨h₀,h₁,h₂⟩ := fejer_polynomial_global m t
  have hf : 0≤F/M^2 := div_nonneg h₀ hM'.le
  have hE : (appendixSamplingFejerEnvelope m r).eval (cos t)=(F/M^2)^r := by
    rw [appendixSamplingFejerEnvelope,eval_mul,eval_C,appendix_fejer_power_value,←mul_assoc,
      inv_mul_cancel₀ hM.ne',one_mul]
  change 0≤(appendixSamplingFejerEnvelope m r).eval (cos t) ∧
    (appendixSamplingFejerEnvelope m r).eval (cos t)≤(2:ℝ)^(2*r)/(1+y)^(2*r)
  rw [hE]
  refine ⟨pow_nonneg hf _,power_tail_envelope r (by dsimp only [y,appendixAngularChord]; positivity)
      (pow_nonneg hf _) ?_ ?_⟩
  · simpa only [one_pow] using pow_le_pow_left₀ hf ((div_le_one hM').mpr h₁) r
  · intro hy
    have hc : 0<appendixAngularChord t := pos_of_mul_pos_right hy hM.le
    have H := pow_le_pow_left₀ hf (div_le_div_of_nonneg_right (h₂ hc) hM'.le) r
    have hD : (1/(appendixAngularChord t)^2)/(M^2)=1/y^2 := by
      dsimp only [y]
      rw [mul_pow]
      field_simp [hc.ne',hM.ne']
    rw [hD] at H
    exact H.trans_eq (by rw [div_pow,one_pow,←pow_mul])

theorem appendix_sampling_reproducing_kernel_decay (m r : ℕ) (hm : 0<m) (t : ℝ) :
    |appendixAngularReproductionKernel m (appendixSamplingFejerEnvelope m r) t|≤
      (((2:ℝ)*(r:ℝ)+3)*(2:ℝ)^(2*r)/(2*π))*appendixSamplingEnvelope m r t := by
  let E := appendixSamplingFejerEnvelope m r
  let L := m+E.natDegree
  let M := (m:ℝ)
  have hM₀ : (1:ℝ)≤M := by dsimp only [M]; exact_mod_cast hm
  have hL : (L:ℝ)≤((r:ℝ)+1)*M := by
    have H := (appendix_sampling_fejer_envelope_degree m r).trans
      (Nat.mul_le_mul_left r (Nat.sub_le _ _))
    have H' : (E.natDegree:ℝ)≤(r:ℝ)*M := by dsimp only [E,M]; exact_mod_cast H
    dsimp only [L]
    push_cast
    nlinarith only [H']
  have hD : |(appendixDirichletPolynomial L).eval (cos t)|≤(2*(r:ℝ)+3)*M := by
    rw [appendix_dirichlet_eval]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have H : |∑ j ∈ Finset.range L, cos ((j+1:ℕ)*t)|≤(L:ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using
        (Finset.sum_le_sum (fun j _ => abs_cos_le_one ((j+1:ℕ)*t)) :
          (∑ j ∈ Finset.range L, |cos ((j+1:ℕ)*t)|)≤∑ _j ∈ Finset.range L, (1:ℝ))
    nlinarith only [H,hL,hM₀]
  obtain ⟨hE,hDecay⟩ := appendix_sampling_fejer_envelope_decay m r hm t
  change |(appendixDirichletPolynomial L).eval (cos t)*E.eval (cos t)/(2*π)|≤_
  rw [abs_div,abs_mul,abs_of_nonneg hE,abs_of_pos (by positivity : 0<(2:ℝ)*π)]
  have h := mul_le_mul hD hDecay hE (by positivity)
  refine (div_le_div_of_nonneg_right h (by positivity : 0≤(2:ℝ)*π)).trans_eq ?_
  dsimp only [appendixSamplingEnvelope,M]
  ring

end
end PersymmetricExtremals
