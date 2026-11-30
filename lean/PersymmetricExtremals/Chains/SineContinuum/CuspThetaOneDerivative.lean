import PersymmetricExtremals.Chains.SineContinuum.CuspComplexTheta
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex MeasureTheory Set Filter
open UpperHalfPlane hiding I
open scoped Real Topology

noncomputable section

private def cuspThetaHalf (τ : ℂ) : ℂ := (τ+1)/2

/-- The odd Jacobi theta function in the angular convention of §8b. -/
def cuspThetaOne (x τ : ℂ) : ℂ :=
  -I*Complex.exp (π*I*τ/4)*Complex.exp (I*x) *
    jacobiTheta₂ (x/(π:ℂ)+cuspThetaHalf τ) τ

/-- The derivative with respect to the angular variable at zero. -/
def cuspThetaOneDerivative (τ : ℂ) : ℂ := deriv (fun x => cuspThetaOne x τ) 0

private theorem cuspThetaHalf_zero (τ : ℂ) :
    jacobiTheta₂ (cuspThetaHalf τ) τ = 0 := by
  let u := cuspThetaHalf τ
  have h := jacobiTheta₂_add_left' (-u) τ
  have h₁ : -u+τ = u-1 := by unfold u cuspThetaHalf; ring
  have h₂ : -((π:ℂ))*I*(τ+2*(-u)) = π*I := by unfold u cuspThetaHalf; ring
  have h₃ := jacobiTheta₂_add_left (u-1) τ
  rw [sub_add_cancel] at h₃
  rw [h₁,← h₃,h₂,Complex.exp_pi_mul_I,jacobiTheta₂_neg_left] at h
  change jacobiTheta₂ u τ = _
  linear_combination h/2

theorem cuspThetaOneDerivative_formula {τ : ℂ} (hτ : 0 < τ.im) :
    cuspThetaOneDerivative τ =
      Complex.exp (π*I*τ/4)*jacobiTheta₂' (cuspThetaHalf τ) τ / ((π:ℂ)*I) := by
  let u := cuspThetaHalf τ
  have hh : HasDerivAt (fun x : ℂ => x/(π:ℂ)+u) ((π:ℂ)⁻¹) 0 := by
    simpa only [id,one_div] using (((hasDerivAt_id (0:ℂ)).div_const (π:ℂ)).add_const u)
  have hJ₀ : HasDerivAt (jacobiTheta₂ · τ) (jacobiTheta₂' u τ) ((0:ℂ)/(π:ℂ)+u) := by
    simpa only [zero_div,zero_add] using hasDerivAt_jacobiTheta₂_fst u hτ
  have hJ := hJ₀.comp (0:ℂ) hh
  have hE : HasDerivAt (fun x : ℂ => Complex.exp (I*x)) I 0 := by
    simpa using (((hasDerivAt_id (0:ℂ)).const_mul I).cexp)
  have h := (hE.mul hJ).const_mul (-I*Complex.exp (π*I*τ/4))
  have hD : HasDerivAt (fun x => cuspThetaOne x τ)
      (Complex.exp (π*I*τ/4)*jacobiTheta₂' u τ / ((π:ℂ)*I)) 0 := by
    convert h using 1
    · funext x
      change -I*Complex.exp (π*I*τ/4)*Complex.exp (I*x)*
          jacobiTheta₂ (x/(π:ℂ)+u) τ =
        -I*Complex.exp (π*I*τ/4)*
          (Complex.exp (I*x)*jacobiTheta₂ (x/(π:ℂ)+u) τ)
      ring
    · change Complex.exp (π*I*τ/4)*jacobiTheta₂' u τ / ((π:ℂ)*I) =
        -I*Complex.exp (π*I*τ/4)*
          (I*jacobiTheta₂ ((0:ℂ)/(π:ℂ)+u) τ +
            Complex.exp (I*0)*(jacobiTheta₂' u τ*(π:ℂ)⁻¹))
      rw [zero_div,zero_add,show jacobiTheta₂ u τ=0 from cuspThetaHalf_zero τ,
        mul_zero,zero_add,Complex.exp_zero,one_mul]
      simp only [div_eq_mul_inv,mul_inv_rev,Complex.inv_I]
      ring
  exact hD.deriv

theorem cuspThetaOneDerivative_S {τ : ℂ} (hτ : 0 < τ.im) :
    cuspThetaOneDerivative (-1/τ) = (-I*τ)^(3/2:ℂ)*cuspThetaOneDerivative τ := by
  let w : ℂ := -1/τ
  let u := cuspThetaHalf τ
  let v := cuspThetaHalf w
  let a := -I*τ
  let J := a^(1/2:ℂ)
  have hτ₀ : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ,hτ⟩
  have hw : 0 < w.im := by
    simpa only [w,cuspFrickeMap,ofReal_one,one_mul] using
      cuspFrickeMap_im_pos (a:=1) zero_lt_one hτ
  have ha : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ₀
  have hJ : J ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl ha)
  have hv : u/τ = -v+1 := by
    unfold u v w cuspThetaHalf
    field_simp [hτ₀]
    ring
  have h := jacobiTheta₂'_functional_equation u τ
  change jacobiTheta₂' u τ =
      1/J*Complex.exp (-π*I*u^2/τ)/τ*
        (jacobiTheta₂' (u/τ) w-2*π*I*u*jacobiTheta₂ (u/τ) w) at h
  rw [hv,jacobiTheta₂_add_left,jacobiTheta₂'_add_left,
    jacobiTheta₂_neg_left,jacobiTheta₂'_neg_left] at h
  have hV : jacobiTheta₂ v w = 0 := cuspThetaHalf_zero w
  rw [hV,mul_zero,sub_zero] at h
  have hn := Complex.exp_ne_zero ((π:ℂ)*I*u^2/τ)
  have hD : jacobiTheta₂' v w = -τ*J*Complex.exp (π*I*u^2/τ)*jacobiTheta₂' u τ := by
    rw [show -(π:ℂ)*I*u^2/τ=-(π*I*u^2/τ) by ring,Complex.exp_neg] at h
    field_simp [hτ₀,hJ,hn] at h
    linear_combination h
  have hE : Complex.exp (π*I*w/4)*Complex.exp (π*I*u^2/τ) =
      Complex.exp (π*I*τ/4)*I := by
    rw [← Complex.exp_add,show (π:ℂ)*I*w/4+π*I*u^2/τ =
      π*I*τ/4+π/2*I by unfold w u cuspThetaHalf; field_simp [hτ₀]; ring,
      Complex.exp_add,Complex.exp_pi_div_two_mul_I]
  have hPow : a*J = a^(3/2:ℂ) := by
    calc
      _ = a^(1:ℂ)*a^(1/2:ℂ) := by rw [cpow_one]
      _ = _ := by rw [← cpow_add _ _ ha,show (1:ℂ)+1/2=3/2 by norm_num]
  change cuspThetaOneDerivative w = a^(3/2:ℂ)*cuspThetaOneDerivative τ
  rw [cuspThetaOneDerivative_formula hw,cuspThetaOneDerivative_formula hτ,hD,← hPow]
  calc
    _ = (-τ*J)*(Complex.exp (π*I*w/4)*Complex.exp (π*I*u^2/τ))*
        jacobiTheta₂' u τ/((π:ℂ)*I) := by ring
    _ = _ := by rw [hE]; unfold a; ring

end
end PersymmetricExtremals.Chains.SineContinuum
