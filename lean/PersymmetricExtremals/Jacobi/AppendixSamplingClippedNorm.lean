import PersymmetricExtremals.Jacobi.AppendixSamplingChebyshevRemez
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory
noncomputable section

/-- The angular transform of the shifted power weight on the retained algebraic interval. -/
def appendixSamplingClippedAngularWeight (γ δ t : ℝ) : ℝ :=
  |sin t| *(δ+(1-δ/2)*(1+cos t))^γ

theorem appendix_sampling_clipped_angular_nonneg (γ : ℝ) {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1) (t : ℝ) :
    0≤appendixSamplingClippedAngularWeight γ δ t := by
  have hD : 0≤1-δ/2 := by linarith only [hδ']
  have hY : 0≤1+cos t := by linarith only [neg_one_le_cos t]
  exact mul_nonneg (abs_nonneg _) (rpow_nonneg (add_nonneg hδ (mul_nonneg hD hY)) _)

theorem appendix_sampling_clipped_angular_continuous (γ : ℝ) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    Continuous (appendixSamplingClippedAngularWeight γ δ) := by
  unfold appendixSamplingClippedAngularWeight
  apply continuous_sin.abs.mul
  have hBase : Continuous (fun t => δ+(1-δ/2)*(1+cos t)) := by fun_prop
  apply hBase.rpow_const
  intro t
  left
  apply ne_of_gt
  exact add_pos_of_pos_of_nonneg hδ (mul_nonneg (by linarith only [hδ']) (by linarith only [neg_one_le_cos t]))

private theorem appendix_sampling_half_angle_equalities (t : ℝ) :
    1+cos t=2*|cos (t/2)|^2 ∧ |sin t|=2*appendixAngularChord t*|cos (t/2)| := by
  have hC := cos_two_mul' (t/2)
  rw [show 2*(t/2)=t by ring] at hC
  have hS := sin_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at hS
  constructor
  · rw [sq_abs]
    linarith only [hC,sin_sq_add_cos_sq (t/2)]
  · rw [hS,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rfl

/-- A uniform comparison of the smoothed angular density and the transported clipped density
on the region retained by the endpoint absorption estimate. -/
theorem appendix_sampling_clipped_density_comparison {γ : ℝ} (hγ : -1/2<γ)
    {L η : ℝ} (hL : 0<L) (hη : 0<η) :
    ∃ D > (0:ℝ), ∀ m : ℕ, 0<m → ∀ δ : ℝ, 0<δ → δ≤1 → δ≤L/(m:ℝ)^2 →
      ∀ t : ℝ, η/(m:ℝ)≤|t| → |t|≤π-η/(m:ℝ) →
        appendixSamplingSmoothWeight 1 (2*γ+1) m t≤D*appendixSamplingClippedAngularWeight γ δ t := by
  let b := 2*γ+1
  let R := 1+π/η
  let B := 2+L*(π/η)^2
  let d := min 1 (B^γ)
  let D := R^(1+b)/(2*d)
  have hb : 0<b := by dsimp only [b]; linarith only [hγ]
  have hR : 0<R := by dsimp only [R]; positivity
  have hB : 0<B := by dsimp only [B]; positivity
  have hd : 0<d := lt_min zero_lt_one (rpow_pos_of_pos hB _)
  have hD : 0<D := div_pos (rpow_pos_of_pos hR _) (by positivity)
  refine ⟨D,hD,?_⟩
  intro m hm δ hδ hδ₁ hδL t ht₀ ht₁
  let M := (m:ℝ)
  let u := appendixAngularChord t
  let v := |cos (t/2)|
  let V := δ+(1-δ/2)*(1+cos t)
  have hM : 0<M := by dsimp only [M]; exact_mod_cast hm
  have hM₀ : 0<η/M := div_pos hη hM
  have ht : |t|≤π := ht₁.trans (sub_le_self _ hM₀.le)
  have hu : (η/M)/π≤u := (div_le_div_of_nonneg_right ht₀ pi_pos.le).trans (appendix_abs_le_angular_chord ht)
  have hv : (η/M)/π≤v := by
    have H : η/M≤π-|t| := by linarith only [ht₁]
    have H₀ : 0≤π-|t| := sub_nonneg.mpr ht
    have H₁ : abs (π-|t|)≤π := by rw [abs_of_nonneg H₀]; exact sub_le_self _ (abs_nonneg _)
    rw [show v=appendixAngularChord (π-|t|) from appendix_cos_half_as_chord ht]
    have H₂ := appendix_abs_le_angular_chord H₁
    rw [abs_of_nonneg H₀] at H₂
    exact (div_le_div_of_nonneg_right H pi_pos.le).trans H₂
  have hu₀ : 0<u := (div_pos hM₀ pi_pos).trans_le hu
  have hv₀ : 0<v := (div_pos hM₀ pi_pos).trans_le hv
  have hSmall {z : ℝ} (hz : (η/M)/π≤z) : 1/M≤(π/η)*z := by
    have hz' := (div_le_iff₀ pi_pos).mp hz
    have hz'' : η/M≤(π*z) := hz'.trans_eq (mul_comm _ _)
    have hh : 1/M≤(π*z)/η := (le_div_iff₀ hη).mpr (hz''.trans_eq' (by ring))
    exact hh.trans_eq (by ring)
  have hu' : u+1/M≤R*u := by dsimp only [R]; nlinarith only [hSmall hu]
  have hv' : v+1/M≤R*v := by dsimp only [R]; nlinarith only [hSmall hv]
  have hScale : 1/2≤1-δ/2 := by linarith only [hδ₁]
  have hScale' : 1-δ/2≤1 := by linarith only [hδ.le]
  have hEq := appendix_sampling_half_angle_equalities t
  have hEq₀ : V=δ+(1-δ/2)*(2*v^2) := by dsimp only [V,v]; rw [hEq.1]
  have hVlo : 1*(v^2)≤V := by
    rw [hEq₀,one_mul]
    have h := mul_le_mul_of_nonneg_right hScale (show 0≤2*v^2 by positivity)
    nlinarith only [hδ.le,h]
  have hVhi : V≤B*v^2 := by
    have h₁ := pow_le_pow_left₀ (by positivity : 0≤1/M) (hSmall hv) 2
    rw [div_pow,one_pow,mul_pow] at h₁
    have h₂ : δ≤L*((π/η)^2*v^2) := by
      refine hδL.trans ?_
      exact (mul_le_mul_of_nonneg_left h₁ hL.le).trans_eq' (by ring)
    have h₃ := mul_le_mul_of_nonneg_right hScale' (show 0≤2*v^2 by positivity)
    rw [hEq₀]
    dsimp only [B]
    nlinarith only [h₂,h₃]
  have hPow := (positive_power_comparison (sq_pos_of_pos hv₀) zero_lt_one hVlo hVhi γ).1
  rw [one_rpow,←rpow_two v,←rpow_mul hv₀.le] at hPow
  have hBase : 2*d*(u*v^b)≤appendixSamplingClippedAngularWeight γ δ t := by
    change _≤|sin t| *V^γ
    rw [hEq.2,show appendixAngularChord t=u from rfl,show |cos (t/2)|=v from rfl]
    have H := mul_le_mul_of_nonneg_left hPow (show 0≤2*u*v by positivity)
    dsimp only [b]
    rw [rpow_add_one hv₀.ne'] 
    exact H.trans_eq' (by dsimp only [d]; ring)
  have hSmooth : appendixSamplingSmoothWeight 1 b m t≤R^(1+b)*(u*v^b) := by
    change (u+1/M)^(1:ℝ)*(v+1/M)^b≤_
    rw [rpow_one,rpow_add hR,rpow_one]
    have H := mul_le_mul hu' (rpow_le_rpow (by positivity) hv' hb.le) (by positivity) (by positivity)
    rw [mul_rpow hR.le hv₀.le] at H
    exact H.trans_eq (by ring)
  have hB₀ := mul_le_mul_of_nonneg_left hBase hD.le
  have hB₁ : D*(2*d*(u*v^b))=R^(1+b)*(u*v^b) := by
    dsimp only [D]
    field_simp [hd.ne']
  exact hSmooth.trans (hB₁ ▸ hB₀)

/-- Exact conversion of the clipped algebraic norm to a smoothed angular problem. -/
theorem appendix_sampling_clipped_weight_transport (γ : ℝ) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (P : ℝ[X]) :
    let d := 1-δ/2
    let e := δ/2
    let Q := P.comp (C d*X+C e)
    (∫ t in (-π)..π, |Q.eval (cos t)|^2*appendixSamplingClippedAngularWeight γ δ t)=
      (2/d)*(∫ y in (-1+δ)..1, |P.eval y|^2*(1+y)^γ) := by
  intro d e Q
  let F (t : ℝ) := |Q.eval (cos t)|^2*appendixSamplingClippedAngularWeight γ δ t
  let x (t : ℝ) := d*cos t+e
  let G (y : ℝ) := |P.eval y|^2*(1+y)^γ
  have hd : 0<d := by dsimp only [d]; linarith only [hδ']
  have hCont : Continuous F := (by fun_prop : Continuous fun t => |Q.eval (cos t)|^2).mul
    (appendix_sampling_clipped_angular_continuous γ hδ hδ')
  have hEven (t : ℝ) : F (-t)=F t := by dsimp only [F,appendixSamplingClippedAngularWeight]; rw [cos_neg,sin_neg,abs_neg]
  have hFull : (∫ t in (-π)..π, F t)=2*(∫ t in (0:ℝ)..π, F t) := by
    have H := intervalIntegral.integral_comp_neg (f := F) (a := -π) (b := 0)
    simp_rw [hEven,neg_zero,neg_neg] at H
    have H' := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hCont.intervalIntegrable (-π) 0) (hCont.intervalIntegrable 0 π)
    linarith only [H,H']
  have hDeriv (t : ℝ) : HasDerivAt x (-(d*sin t)) t := by
    have H := ((hasDerivAt_cos t).const_mul d).add_const e
    convert H using 1
    ring
  have hX₀ : x 0=1 := by dsimp only [x,d,e]; rw [cos_zero]; ring
  have hX₁ : x π= -1+δ := by dsimp only [x,d,e]; rw [cos_pi]; ring
  have hT :
      (∫ t in (0:ℝ)..π, G (x t)*(d*sin t))=∫ y in (-1+δ)..1, G y := by
    have H := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (f := x) (f' := fun t => -(d*sin t)) (g := G)
      (by dsimp only [x]; fun_prop)
      (fun t _ => hDeriv t)
      (fun t ht => by
        rw [min_eq_left pi_pos.le,max_eq_right pi_pos.le] at ht
        exact neg_nonpos.mpr (mul_nonneg hd.le (sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le)))
    simp only [Function.comp_apply,mul_neg,intervalIntegral.integral_neg,hX₀,hX₁] at H
    rw [intervalIntegral.integral_symm (f := G) (-1+δ) 1] at H
    linarith only [H]
  have hEq : (∫ t in (0:ℝ)..π, F t)=(1/d)*(∫ t in (0:ℝ)..π, G (x t)*(d*sin t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    rw [uIoo_of_le pi_pos.le] at ht
    have hSin := sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le
    have hX : δ+(1-δ/2)*(1+cos t)=1+x t := by dsimp only [x,d,e]; ring
    have hQ : Q.eval (cos t)=P.eval (x t) := by simp only [Q,x,eval_comp,eval_add,eval_mul,eval_C,eval_X]
    change |Q.eval (cos t)|^2*(|sin t| *(δ+(1-δ/2)*(1+cos t))^γ)=_
    rw [hQ,abs_of_nonneg hSin,hX]
    dsimp only [G]
    field_simp [hd.ne']
  rw [hFull,hEq,hT]
  ring

end
end PersymmetricExtremals
