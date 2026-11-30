import PersymmetricExtremals.Christoffel.MeasureMoments
import Mathlib.Analysis.Calculus.Taylor

namespace PersymmetricExtremals.Christoffel.PolynomialFamily

open Polynomial Real Set MeasureTheory Filter
noncomputable section

private theorem taylor_two_bound_on_left {H : ℝ → ℝ} (hH : ContDiffOn ℝ 2 H (Iic 1))
    {B : ℝ} (hB : ∀ t<1, |iteratedDeriv 2 H t|≤B) {x y : ℝ} (hx : x≤1) (hy : y≤1) :
    |H x-H y-derivWithin H (Iic 1) y*(x-y)|≤(B/2)*(x-y)^2 := by
  by_cases hxy : y=x
  · subst x
    rw [sub_self,sub_self,mul_zero,sub_zero,abs_zero,zero_pow two_ne_zero,mul_zero]
  have hS : uIcc y x ⊆ Iic 1 := fun t ht => ht.2.trans (max_le hy hx)
  obtain ⟨ξ,hξ,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hxy (hH.mono hS)
  have hDiffY : DifferentiableWithinAt ℝ H (Iic 1) y := hH.differentiableOn (by norm_num) y hy
  have hd : derivWithin H (uIcc y x) y=derivWithin H (Iic 1) y :=
    (hDiffY.hasDerivWithinAt.mono hS).derivWithin (uniqueDiffOn_uIcc hxy y left_mem_uIcc)
  have ht : taylorWithinEval H 1 (uIcc y x) y x=H y+derivWithin H (Iic 1) y*(x-y) := by
    rw [show (1:ℕ)=0+1 by decide,taylorWithinEval_succ,taylor_within_zero_eval,iteratedDerivWithin_one,hd]
    norm_num [smul_eq_mul,mul_comm]
  rw [ht] at h
  have hEq : H x-H y-derivWithin H (Iic 1) y*(x-y)=
      iteratedDeriv 2 H ξ*(x-y)^2/2 := by
    calc
      _ = H x-(H y+derivWithin H (Iic 1) y*(x-y)) := by ring
      _ = _ := by simpa [Nat.factorial] using h
  have hξ' : ξ<1 := hξ.2.trans_le (max_le hy hx)
  rw [hEq,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (x-y)),abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hB ξ hξ') (sq_nonneg _))
    (by norm_num)).trans_eq (by ring)

/-- The Taylor bound (A.19) for the compactly supported probability measure. -/
theorem taylor_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ} (hμ : ∀ᵐ x ∂μ, x∈Icc L 1)
    {m : ℕ} (P : PolynomialFamily μ (m+1)) (h₀ : 0<m)
    (y : ℝ) (hy : y≤1) (H : ℝ → ℝ) (hH : ContDiffOn ℝ 2 H (Iic 1)) (B : ℝ)
    (hB : ∀ t<1, |iteratedDeriv 2 H t|≤B) :
    let j : Fin m := ⟨m-1,Nat.sub_lt h₀ (by decide)⟩
    let R := P.minimizer m y
    let Λ := P.value m y
    let p := P.polynomial (Fin.last m)
    let q := P.polynomial j.castSucc
    let a := P.coupling m
    |(∫ x, H x*(R.eval x)^2 ∂μ)-H y*Λ|≤
      Λ^2*a*(|derivWithin H (Iic 1) y*p.eval y*q.eval y|+(B/2)*a*((p.eval y)^2+(q.eval y)^2)) := by
  let j : Fin m := ⟨m-1,Nat.sub_lt h₀ (by decide)⟩
  let R := P.minimizer m y
  let Λ := P.value m y
  let p := P.polynomial (Fin.last m)
  let q := P.polynomial j.castSucc
  let a := P.coupling m
  let Hd := derivWithin H (Iic 1) y
  let F (x : ℝ) := (R.eval x)^2
  let e (x : ℝ) := H x-H y-Hd*(x-y)
  let μ₁ := ∫ x, (x-y)*F x ∂μ
  let μ₂ := ∫ x, (x-y)^2*F x ∂μ
  let A := ∫ x, H x*F x ∂μ
  let E := ∫ x, e x*F x ∂μ
  have ha : 0≤a := (P.coupling_pos h₀ (Nat.lt_succ_self m)).le
  have hF : Continuous F := R.continuous.pow 2
  have hS : ContinuousOn H (Icc L 1) := hH.continuousOn.mono fun _ hx => hx.2
  have he : ContinuousOn e (Icc L 1) :=
    (hS.sub continuousOn_const).sub (continuousOn_const.mul (continuous_id.sub continuous_const).continuousOn)
  have hIF : Integrable F μ := integrable_continuous_on_support hμ hF.continuousOn
  have hIA : Integrable (fun x => H x*F x) μ := integrable_continuous_on_support hμ (hS.mul hF.continuousOn)
  have hIE : Integrable (fun x => e x*F x) μ := integrable_continuous_on_support hμ (he.mul hF.continuousOn)
  have hI₁ : Integrable (fun x => (x-y)*F x) μ :=
    integrable_continuous_on_support hμ (((continuous_id.sub continuous_const).mul hF).continuousOn)
  have hI₂ : Integrable (fun x => (x-y)^2*F x) μ :=
    integrable_continuous_on_support hμ ((((continuous_id.sub continuous_const).pow 2).mul hF).continuousOn)
  have hMass : (∫ x, F x ∂μ)=Λ := by
    have h := P.minimizer_norm hμ h₀ (Nat.le_succ m) y
    rw [pairing_eq_integral] at h
    simpa only [F,R,Λ,pow_two] using h
  have hDecomp : A-H y*Λ=Hd*μ₁+E := by
    calc
      _ = ∫ x, (H x-H y)*F x ∂μ := by
        unfold A
        rw [←hMass,←integral_const_mul,←integral_sub hIA (hIF.const_mul (H y))]
        congr 1
        funext x
        ring
      _ = _ := by
        unfold μ₁ E
        rw [←integral_const_mul,←integral_add (hI₁.const_mul Hd) hIE]
        congr 1
        funext x
        unfold e
        ring
  have hRest : |E|≤(B/2)*μ₂ := by
    unfold E μ₂
    refine abs_integral_le_integral_abs.trans ?_
    rw [←integral_const_mul]
    apply integral_mono_ae hIE.abs (hI₂.const_mul (B/2))
    filter_upwards [hμ] with x hx
    rw [abs_mul,abs_of_nonneg (sq_nonneg (R.eval x))]
    exact (mul_le_mul_of_nonneg_right (taylor_two_bound_on_left hH hB hx.2 hy)
      (sq_nonneg _)).trans_eq (by ring)
  have hM₁ : μ₁=-(Λ^2*a*p.eval y*q.eval y) := (P.centered_moments hμ h₀ y).1
  have hM₂ : μ₂=Λ^2*a^2*((p.eval y)^2+(q.eval y)^2) := (P.centered_moments hμ h₀ y).2
  change |A-H y*Λ|≤Λ^2*a*(|Hd*p.eval y*q.eval y|+(B/2)*a*((p.eval y)^2+(q.eval y)^2))
  rw [hDecomp]
  refine (abs_add_le _ _).trans ((add_le_add_right hRest _).trans_eq ?_)
  rw [hM₁,hM₂]
  have heq : |Hd * (-(Λ^2*a*p.eval y*q.eval y))|=Λ^2*a*|Hd*p.eval y*q.eval y| := by
    rw [show Hd * (-(Λ^2*a*p.eval y*q.eval y))= -(Λ^2*a*(Hd*p.eval y*q.eval y)) by ring,
      abs_neg,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg _) ha)]
  rw [heq]
  ring

end
end PersymmetricExtremals.Christoffel.PolynomialFamily
