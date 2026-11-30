import PersymmetricExtremals.Jacobi.AppendixSamplingNormAbsorption
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory
noncomputable section

private theorem appendix_chebyshev_outside_cap {m : ℕ} (hm : 0<m) {L x : ℝ} (hL : 0≤L)
    (hx : 1≤x) (hX : x≤1+L/(m:ℝ)^2) :
    (Chebyshev.T ℝ (m:ℤ)).eval x≤exp (L*(2+L)/2) := by
  let M := (m:ℝ)
  let t := arcosh x
  have hM₀ : 0<M := by dsimp only [M]; exact_mod_cast hm
  have hM₁ : 1≤M := by dsimp only [M]; exact_mod_cast hm
  have ht : 0≤t := arcosh_nonneg hx
  have hC : cosh t=x := cosh_arcosh hx
  have ht' : t≤sqrt (x^2-1) := by
    have h := self_le_sinh_iff.mpr ht
    simpa only [t,sinh_arcosh hx] using h
  have hX₂ : 0≤x^2-1 := by nlinarith only [hx,sq_nonneg (x-1)]
  have htsq : t^2≤x^2-1 := by
    have h := pow_le_pow_left₀ ht ht' 2
    rwa [sq_sqrt hX₂] at h
  have hN₂ : 1≤M^2 := one_le_pow₀ hM₁
  have hX' : x+1≤2+L := by
    have h := div_le_self hL hN₂
    linarith only [hX,h]
  have hMM : M^2*(x-1)≤L := by
    have H : x-1≤L/M^2 := by linarith only [hX]
    exact ((le_div_iff₀ (sq_pos_of_pos hM₀)).mp H).trans_eq' (by ring)
  have hR : (M*t)^2≤L*(2+L) := by
    calc
      _ ≤ M^2*(x^2-1) := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left htsq (sq_nonneg _)
      _ = (M^2*(x-1))*(x+1) := by ring
      _ ≤ _ := mul_le_mul hMM hX' (by linarith only [hx]) hL
  rw [←hC,Chebyshev.T_real_cosh,Int.cast_natCast]
  exact (cosh_le_exp_half_sq (M*t)).trans (exp_le_exp.mpr (div_le_div_of_nonneg_right hR (by norm_num)))

/-- Uniform Chebyshev continuation across a layer of algebraic width of order (1/m²). -/
theorem appendix_sampling_exterior_polynomial_bound {m : ℕ} (hm : 0<m)
    {L A : ℝ} (hL : 0≤L) (hA : 0<A) (P : ℝ[X]) (hP : P.natDegree≤m)
    (hSup : ∀ x∈Icc (-1:ℝ) 1, |P.eval x|≤A) :
    ∀ x∈Icc (-1-L/(m:ℝ)^2) (-1:ℝ), |P.eval x|≤exp (L*(2+L)/2)*A := by
  intro x hx
  let R := P.comp (-X:ℝ[X])
  let Q := C A⁻¹ * R
  have hR : R.natDegree≤m := by
    refine natDegree_comp_le.trans ?_
    simpa only [natDegree_neg,natDegree_X,mul_one] using hP
  have hQ : Q.natDegree≤m := (natDegree_C_mul_le ..).trans hR
  have hEval (y : ℝ) : Q.eval y=A⁻¹*P.eval (-y) := by
    simp only [Q,R,eval_mul,eval_C,eval_comp,eval_neg,eval_X]
  have hSup₁ (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : |Q.eval y|≤1 := by
    have h := hSup (-y) ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    rw [hEval,abs_mul,abs_of_pos (inv_pos.mpr hA)]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hA.le)).trans_eq (inv_mul_cancel₀ hA.ne')
  have hDeg : Q.degree≤m := degree_le_natDegree.trans (by exact_mod_cast hQ)
  have hDeg' : (-Q).degree≤m := by simpa only [degree_neg] using hDeg
  have hy : 1≤ -x := by linarith only [hx.2]
  have hY : -x≤1+L/(m:ℝ)^2 := by linarith only [hx.1]
  have H := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hy hDeg hSup₁
  have H' := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hy hDeg'
    (fun y hy' => by simpa only [eval_neg,abs_neg] using hSup₁ y hy')
  simp only [Function.iterate_zero_apply] at H H'
  rw [eval_neg] at H'
  have hc := appendix_chebyshev_outside_cap hm hL hy hY
  have h := (abs_le.mpr ⟨neg_le.mp H',H⟩).trans hc
  rw [hEval,neg_neg,abs_mul,abs_of_pos (inv_pos.mpr hA),←div_eq_inv_mul] at h
  exact (div_le_iff₀ hA).mp h

/-- The exterior estimate also applies to a zero upper bound by continuity in that bound. -/
theorem appendix_sampling_exterior_polynomial_bound_nonneg {m : ℕ} (hm : 0<m)
    {L A : ℝ} (hL : 0≤L) (hA : 0≤A) (P : ℝ[X]) (hP : P.natDegree≤m)
    (hSup : ∀ x∈Icc (-1:ℝ) 1, |P.eval x|≤A) :
    ∀ x∈Icc (-1-L/(m:ℝ)^2) (-1:ℝ), |P.eval x|≤exp (L*(2+L)/2)*A := by
  intro x hx
  let K := exp (L*(2+L)/2)
  have hK : 0<K := exp_pos _
  change |P.eval x|≤K*A
  by_contra! h
  let ε := (|P.eval x|-K*A)/2
  have hε : 0<ε := by dsimp only [ε]; linarith only [h]
  have hδ : 0<ε/K := div_pos hε hK
  have hRange := appendix_sampling_exterior_polynomial_bound hm hL
    (add_pos_of_nonneg_of_pos hA hδ) P hP
      (fun y hy => (hSup y hy).trans (le_add_of_nonneg_right hδ.le)) x hx
  have hEq : K*(A+ε/K)=K*A+ε := by field_simp [hK.ne']
  change |P.eval x|≤K*(A+ε/K) at hRange
  rw [hEq] at hRange
  dsimp only [ε] at hRange
  linarith only [hRange,h]

/-- A global squared supremum bound with the larger of the two angular exponents. -/
theorem appendix_sampling_weighted_supremum {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    ∃ C > (0:ℝ), ∀ m : ℕ, 0<m → ∀ P : ℝ[X], P.natDegree≤m →
      ∀ x∈Icc (-1:ℝ) 1, |P.eval x|^2≤
        C*(m:ℝ)^(b+1)*(∫ t in (-π)..π, |P.eval (cos t)|^2*appendixSamplingSmoothWeight a b m t) := by
  have hb := ha.trans hab
  obtain ⟨K,hK,hPoint⟩ := appendix_sampling_smooth_weight_pointwise ha hb
  let d := min ((1/2:ℝ)^a) ((1/2:ℝ)^b)
  have hd : 0<d := lt_min (rpow_pos_of_pos (by norm_num) _) (rpow_pos_of_pos (by norm_num) _)
  refine ⟨K/d,div_pos hK hd,?_⟩
  intro m hm P hP x hx
  let M := (m:ℝ)
  let δ := 1/M
  let t := arccos x
  let u := appendixAngularChord t
  let v := |cos (t/2)|
  let A := appendixSamplingSmoothWeight a b m
  let I := ∫ s in (-π)..π, |P.eval (cos s)|^2*A s
  have hM : 0<M := by dsimp only [M]; exact_mod_cast hm
  have hM' : 1≤M := by dsimp only [M]; exact_mod_cast hm
  have hδ : 0<δ := div_pos zero_lt_one hM
  have hδ₁ : δ≤1 := (div_le_one hM).mpr hM'
  have hu : 0≤u := abs_nonneg _
  have hv : 0≤v := abs_nonneg _
  have hU : (1/2:ℝ)≤u ∨ (1/2:ℝ)≤v := by
    by_contra! h
    have H : u^2+v^2=1 := by dsimp only [u,v,appendixAngularChord]; rw [sq_abs,sq_abs]; exact sin_sq_add_cos_sq _
    nlinarith only [H,pow_lt_pow_left₀ h.1 hu (by decide : (2:ℕ)≠0),
      pow_lt_pow_left₀ h.2 hv (by decide : (2:ℕ)≠0)]
  have hLow : d*δ^b≤A t := by
    change d*δ^b≤(u+δ)^a*(v+δ)^b
    rcases hU with h|h
    · have h₀ : (1/2:ℝ)^a≤(u+δ)^a := rpow_le_rpow (by norm_num) (h.trans (le_add_of_nonneg_right hδ.le)) ha
      have h₁ : δ^b≤(v+δ)^b := rpow_le_rpow hδ.le (le_add_of_nonneg_left hv) hb
      exact mul_le_mul ((min_le_left _ _).trans h₀) h₁ (by positivity) (by positivity)
    · have h₀ : δ^b≤(u+δ)^a := (rpow_le_rpow_of_exponent_ge hδ hδ₁ hab).trans
        (rpow_le_rpow hδ.le (le_add_of_nonneg_left hu) ha)
      have h₁ : (1/2:ℝ)^b≤(v+δ)^b := rpow_le_rpow (by norm_num) (h.trans (le_add_of_nonneg_right hδ.le)) hb
      rw [mul_comm d]
      exact mul_le_mul h₀ ((min_le_right _ _).trans h₁) hd.le (by positivity)
  have hBound := hPoint m hm P hP t
  have hx' : cos t=x := cos_arccos hx.1 hx.2
  change A t*|P.eval (cos t)|^2≤K*M*I at hBound
  rw [hx'] at hBound
  have H := (mul_le_mul_of_nonneg_right hLow (sq_nonneg _)).trans hBound
  change |P.eval x|^2≤(K/d)*M^(b+1)*I
  have hDen : 0<d*δ^b := mul_pos hd (rpow_pos_of_pos hδ _)
  refine (le_div_iff₀ hDen).mpr ((mul_comm _ _).le.trans H) |>.trans_eq ?_
  dsimp only [δ]
  rw [one_div,inv_rpow hM.le,rpow_add_one hM.ne']
  field_simp [hd.ne',(rpow_pos_of_pos hM b).ne']

end
end PersymmetricExtremals
