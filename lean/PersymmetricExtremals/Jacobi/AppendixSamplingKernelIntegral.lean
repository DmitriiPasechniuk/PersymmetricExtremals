import PersymmetricExtremals.Jacobi.AppendixSamplingKernelEnvelope

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory
noncomputable section

theorem appendix_sampling_envelope_continuous (m r : ℕ) : Continuous (appendixSamplingEnvelope m r) := by
  unfold appendixSamplingEnvelope appendixAngularChord
  apply continuous_const.div (by fun_prop)
  intro t
  positivity

theorem appendix_sampling_envelope_periodic (m r : ℕ) :
    Function.Periodic (appendixSamplingEnvelope m r) (2*π) := by
  intro t
  unfold appendixSamplingEnvelope
  rw [appendix_angular_chord_periodic]

theorem appendix_sampling_envelope_even (m r : ℕ) : Function.Even (appendixSamplingEnvelope m r) := by
  intro t
  unfold appendixSamplingEnvelope
  rw [appendix_angular_chord_even]

theorem appendix_sampling_envelope_pos {m : ℕ} (hm : 0<m) (r : ℕ) (t : ℝ) :
    0<appendixSamplingEnvelope m r t := by
  unfold appendixSamplingEnvelope appendixAngularChord
  positivity

private theorem sampling_envelope_le_base (m r : ℕ) (t : ℝ) :
    appendixSamplingEnvelope m r t≤(m:ℝ) := by
  unfold appendixSamplingEnvelope appendixAngularChord
  have H : (1:ℝ)≤1+(m:ℝ)*|sin (t/2)| := le_add_of_nonneg_right (by positivity)
  exact div_le_self (Nat.cast_nonneg _) (one_le_pow₀ H)

private theorem sampling_envelope_le_tail {m : ℕ} (hm : 0<m) (r : ℕ) {t : ℝ} (ht : |t|≤π) (h₀ : t≠0) :
    appendixSamplingEnvelope m r t≤(m:ℝ)*(π/((m:ℝ)*|t|))^(2*r) := by
  have hM : 0<(m:ℝ) := by exact_mod_cast hm
  have H := mul_le_mul_of_nonneg_left (appendix_abs_le_angular_chord ht) hM.le
  have H' : 0<(m:ℝ)*(|t|/π) := mul_pos hM (div_pos (abs_pos.mpr h₀) pi_pos)
  unfold appendixSamplingEnvelope
  calc
    _ ≤ (m:ℝ)/(((m:ℝ)*(|t|/π))^(2*r)) :=
      div_le_div_of_nonneg_left hM.le (pow_pos H' _) (pow_le_pow_left₀ H'.le
        (H.trans (le_add_of_nonneg_left zero_le_one)) _)
    _ = (m:ℝ)/((((m:ℝ)*|t|)/π)^(2*r)) := by
      rw [←mul_div_assoc]
    _ = ((m:ℝ)*π^(2*r))/(((m:ℝ)*|t|)^(2*r)) := by
      rw [div_pow,div_div_eq_mul_div]
    _ = _ := by rw [div_pow,mul_div_assoc]

/-- Full-period integration centered at the point where the kernel is evaluated. -/
theorem appendix_sampling_envelope_shift (m r : ℕ) {g : ℝ → ℝ}
    (hg : Function.Periodic g (2*π)) (t a : ℝ) :
    (∫ u in a..(a+2*π), g u*appendixSamplingEnvelope m r (t-u))=
      ∫ s in (-π)..π, g (t-s)*appendixSamplingEnvelope m r s := by
  let F (u : ℝ) := g u*appendixSamplingEnvelope m r (t-u)
  have hF : Function.Periodic F (2*π) := by
    intro u
    dsimp only [F]
    rw [hg,show t-(u+2*π)=(t-u)-2*π by ring,(appendix_sampling_envelope_periodic m r).sub_eq]
  have h := intervalIntegral.integral_comp_sub_left (f := F) (a := -π) (b := π) t
  rw [sub_neg_eq_add,show t+π=(t-π)+(2*π) by ring,hF.intervalIntegral_add_eq (t-π) a] at h
  simpa only [F,sub_sub_cancel] using h.symm

/-- The same dyadic estimate controls the positive reproducing envelope at every point of the circle. -/
theorem appendix_sampling_envelope_weighted_integral {a b : ℝ} (ha : -1<a) (hb : -1<b)
    (m r : ℕ) (hm : 0<m) {D : ℝ} (hD : 0<D)
    (hDoubling : ∀ t v : ℝ, 0<v →
      (∫ u in t-2*v..t+2*v, appendixAngularWeight a b u)≤
        D*(∫ u in t-v..t+v, appendixAngularWeight a b u))
    (hPower : D/(2:ℝ)^(2*r)≤1/2) (t a₀ : ℝ) :
    (∫ u in a₀..(a₀+2*π), appendixAngularWeight a b u*appendixSamplingEnvelope m r (t-u))≤
      (2*π^(2*r)*D)*appendixAngularAverage a b m t := by
  rw [appendix_sampling_envelope_shift m r (appendix_angular_weight_periodic a b)]
  exact appendix_angular_power_tail_integral ha hb m r hm hD hDoubling hPower _
    (appendix_sampling_envelope_continuous m r)
    (fun s hs => ⟨sampling_envelope_le_base m r s,sampling_envelope_le_tail hm r hs⟩) t

private theorem sampling_envelope_doubling_const (t v : ℝ) (_hv : 0<v) :
    (∫ u in t-2*v..t+2*v, appendixAngularWeight 0 0 u)≤
      2*(∫ u in t-v..t+v, appendixAngularWeight 0 0 u) := by
  simp only [appendixAngularWeight,rpow_zero,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  linarith

theorem appendix_sampling_envelope_mass {m : ℕ} (hm : 0<m) {r : ℕ} (hr : 1≤r) :
    (∫ s in (-π)..π, appendixSamplingEnvelope m r s)≤8*π^(2*r) := by
  have hPower : (2:ℝ)/2^(2*r)≤1/2 := by
    apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^(2*r))).mpr
    have H : (2:ℝ)^2≤2^(2*r) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at H
    linarith only [H]
  have H := appendix_angular_power_tail_integral (by norm_num : (-1:ℝ)<0) (by norm_num : (-1:ℝ)<0)
    m r hm (by norm_num : (0:ℝ)<2) sampling_envelope_doubling_const hPower _
    (appendix_sampling_envelope_continuous m r)
    (fun s hs => ⟨sampling_envelope_le_base m r s,sampling_envelope_le_tail hm r hs⟩) 0
  have hM : 0<(m:ℝ) := by exact_mod_cast hm
  have hConst : appendixAngularAverage 0 0 m 0=2 := by
    simp only [appendixAngularAverage,appendixAngularWeight,rpow_zero,
      intervalIntegral.integral_const,smul_eq_mul,mul_one]
    field_simp [hM.ne']
    ring
  rw [hConst] at H
  simp only [appendixAngularWeight,rpow_zero,one_mul] at H
  exact H.trans_eq (by ring)

private theorem weighted_continuous_square_bound {A f : ℝ → ℝ} (hA : Continuous A) (hf : Continuous f)
    (hPos : ∀ t, 0≤A t) (hMass : 0<∫ t in (-π)..π, A t) :
    (∫ t in (-π)..π, A t*f t)^2≤(∫ t in (-π)..π, A t)*(∫ t in (-π)..π, A t*(f t)^2) := by
  let X := ∫ t in (-π)..π, A t
  let Y := ∫ t in (-π)..π, A t*f t
  let Z := ∫ t in (-π)..π, A t*(f t)^2
  let avg := Y/X
  have hZ : Continuous (fun t => A t*(f t)^2) := hA.mul (hf.pow _)
  have hY : Continuous (fun t => A t*f t) := hA.mul hf
  have h₀ : 0≤∫ t in (-π)..π, A t*(f t-avg)^2 :=
    intervalIntegral.integral_nonneg (by linarith only [pi_pos]) (fun t _ => mul_nonneg (hPos t) (sq_nonneg _))
  have hEq (t : ℝ) : A t*(f t-avg)^2=(A t*(f t)^2+(-(2*avg))*(A t*f t))+avg^2*A t := by ring
  have hY' : IntervalIntegrable (fun t => (-(2*avg))*(A t*f t)) volume (-π) π :=
    (continuous_const.mul hY).intervalIntegrable _ _
  have hZ' : IntervalIntegrable (fun t => A t*(f t)^2+(-(2*avg))*(A t*f t)) volume (-π) π :=
    (hZ.add (continuous_const.mul hY)).intervalIntegrable _ _
  have hA' : IntervalIntegrable (fun t => avg^2*A t) volume (-π) π :=
    (continuous_const.mul hA).intervalIntegrable _ _
  simp_rw [hEq] at h₀
  rw [intervalIntegral.integral_add hZ' hA',
    intervalIntegral.integral_add (hZ.intervalIntegrable _ _) hY',
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h₀
  change 0≤Z+(-(2*avg))*Y+avg^2*X at h₀
  change Y^2≤X*Z
  have hX : 0<X := hMass
  have H := mul_nonneg hX.le h₀
  have hId : X*(Z+(-(2*avg))*Y+avg^2*X)=X*Z-Y^2 := by
    dsimp only [avg]
    field_simp [hX.ne']
    ring
  rw [hId] at H
  linarith only [H]

/-- Squared polynomial values are bounded by a uniformly local integral of their squares. -/
theorem appendix_sampling_reproducing_square (r : ℕ) (hr : 1≤r) :
    ∃ C > (0:ℝ), ∀ m : ℕ, 0<m → ∀ P : ℝ[X], P.natDegree≤m → ∀ t : ℝ,
      |P.eval (cos t)|^2≤C*(∫ u in (-π)..π, |P.eval (cos u)|^2*appendixSamplingEnvelope m r (t-u)) := by
  let D := ((2:ℝ)*(r:ℝ)+3)*(2:ℝ)^(2*r)/(2*π)
  let C := D^2*(8*π^(2*r))
  have hD : 0<D := by dsimp only [D]; positivity
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro m hm P hP t
  let E := appendixSamplingFejerEnvelope m r
  let A := appendixSamplingEnvelope m r
  let K := appendixAngularReproductionKernel m E
  let f (s : ℝ) := P.eval (cos (t-s))
  have hE : E.eval 1=1 := appendix_sampling_fejer_envelope_one m r hm
  have hA : Continuous A := appendix_sampling_envelope_continuous m r
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hK : Continuous K := by
    change Continuous (fun s => (appendixDirichletPolynomial (m+E.natDegree)).eval (cos s)*E.eval (cos s)/(2*π))
    fun_prop
  have hNon (s : ℝ) : 0≤A s := (appendix_sampling_envelope_pos hm r s).le
  have hSum : 0<∫ u in (-π)..π, A u := by
    apply intervalIntegral.integral_pos (by linarith only [pi_pos]) hA.continuousOn (fun u _ => hNon u)
    exact ⟨0,⟨neg_nonpos.mpr pi_pos.le,pi_pos.le⟩,appendix_sampling_envelope_pos hm r 0⟩
  have hExact : (∫ s in (-π)..π, K s*f s)=P.eval (cos t) :=
    appendix_angular_exact_reproduction E P hE hP t
  have hMajor : |P.eval (cos t)|≤D*(∫ s in (-π)..π, A s*|f s|) := by
    rw [←hExact,←intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith only [pi_pos])).trans ?_
    apply intervalIntegral.integral_mono_on (by linarith only [pi_pos])
      (((hK.mul hf).abs).intervalIntegrable _ _)
      ((continuous_const.mul (hA.mul hf.abs)).intervalIntegrable _ _)
    intro s _
    change |K s*f s|≤D*(A s*|f s|)
    rw [abs_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (appendix_sampling_reproducing_kernel_decay m r hm s) (abs_nonneg _)
  have hBound := weighted_continuous_square_bound hA hf.abs hNon hSum
  have hL := pow_le_pow_left₀ (abs_nonneg _) hMajor 2
  rw [mul_pow] at hL
  have hInt : 0≤∫ s in (-π)..π, A s*|f s|^2 :=
    intervalIntegral.integral_nonneg (by linarith only [pi_pos]) (fun s _ => mul_nonneg (hNon s) (sq_nonneg _))
  have hNorm := appendix_sampling_envelope_mass hm hr
  have hPperiod : Function.Periodic (fun u => |P.eval (cos u)|^2) (2*π) := by
    intro u
    simp only [cos_add_two_pi]
  have hPer := appendix_sampling_envelope_shift m r hPperiod t (-π)
  rw [show -π+2*π=π by ring] at hPer
  calc
    _ ≤ D^2*(∫ s in (-π)..π, A s*|f s|)^2 := hL
    _ ≤ D^2*((∫ s in (-π)..π, A s)*(∫ s in (-π)..π, A s*|f s|^2)) :=
      mul_le_mul_of_nonneg_left hBound (sq_nonneg _)
    _ ≤ C*(∫ s in (-π)..π, A s*|f s|^2) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNorm hInt) (sq_nonneg _)).trans_eq
        (by dsimp only [C]; ring)
    _ = _ := by
      rw [hPer]
      congr 1
      exact intervalIntegral.integral_congr fun s _ => mul_comm _ _

end
end PersymmetricExtremals
