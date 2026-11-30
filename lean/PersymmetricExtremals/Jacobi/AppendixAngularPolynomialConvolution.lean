import PersymmetricExtremals.Jacobi.AppendixAngularApproximationKernel
import Mathlib.Algebra.Polynomial.Sequence

namespace PersymmetricExtremals

open Polynomial Real MeasureTheory Set
noncomputable section

theorem appendix_integral_odd_symmetric {g : ℝ → ℝ} (hg : Function.Odd g) :
    (∫ x in (-π)..π, g x)=0 := by
  have h := intervalIntegral.integral_comp_neg (f := g) (a := -π) (b := π)
  simp only [neg_neg] at h
  simp_rw [show ∀ x : ℝ, g (-x)= -g x from hg,intervalIntegral.integral_neg] at h
  linarith only [h]

/-- Convolution with an even angular weight preserves algebraic polynomials in cosine
and their degree cap. -/
theorem appendix_angular_convolution_polynomial {U : ℝ → ℝ}
    (hEven : Function.Even U) (hU : IntervalIntegrable U volume (-π) π)
    {d : ℕ} (P : ℝ[X]) (hP : P.natDegree≤d) :
    ∃ Q : ℝ[X], Q.natDegree≤d ∧ ∀ t : ℝ,
      Q.eval (cos t)=∫ x in (-π)..π, U x*P.eval (cos (t-x)) := by
  let S : Polynomial.Sequence ℝ := ⟨fun j => Chebyshev.T ℝ (j:ℤ),fun j => by
    rw [Chebyshev.degree_T,Int.natAbs_natCast]⟩
  have hSpan : P∈Submodule.span ℝ (S '' Iio (d+1)) := by
    rw [S.span_degreeLT (fun j _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero j))),
      mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP)
  have hInt (R : ℝ[X]) (t : ℝ) : IntervalIntegrable (fun x => U x*R.eval (cos (t-x))) volume (-π) π :=
    hU.mul_continuousOn (((R.continuous.comp continuous_cos).comp (continuous_const.sub continuous_id)).continuousOn)
  refine Submodule.span_induction (p := fun R _ => ∃ Q : ℝ[X], Q.natDegree≤d ∧ ∀ t : ℝ,
    Q.eval (cos t)=∫ x in (-π)..π, U x*R.eval (cos (t-x))) ?_ ?_ ?_ ?_ hSpan
  · rintro _ ⟨j,hj,rfl⟩
    let C := ∫ x in (-π)..π, U x*cos ((j:ℝ)*x)
    let Q := C • S j
    have hQ : Q.natDegree≤d := by
      refine (natDegree_smul_le ..).trans ?_
      rw [S.natDegree_eq]
      exact Nat.le_of_lt_succ (show j<d+1 from hj)
    refine ⟨Q,hQ,?_⟩
    intro t
    have hCos : IntervalIntegrable (fun x => U x*cos ((j:ℝ)*x)) volume (-π) π :=
      hU.mul_continuousOn ((continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
    have hSin : IntervalIntegrable (fun x => U x*sin ((j:ℝ)*x)) volume (-π) π :=
      hU.mul_continuousOn ((continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
    have hOdd : Function.Odd (fun x => U x*sin ((j:ℝ)*x)) := by
      intro x
      change U (-x)*sin ((j:ℝ)*(-x))= -(U x*sin ((j:ℝ)*x))
      rw [hEven,mul_neg,sin_neg,mul_neg]
    have hZero := appendix_integral_odd_symmetric hOdd
    have hEval (v : ℝ) : (S j).eval (cos v)=cos ((j:ℝ)*v) := by
      simpa only [Int.cast_natCast] using (Chebyshev.T_real_cos v (j:ℤ))
    have hEq (x : ℝ) : U x*(S j).eval (cos (t-x))=
        cos ((j:ℝ)*t)*(U x*cos ((j:ℝ)*x))+sin ((j:ℝ)*t)*(U x*sin ((j:ℝ)*x)) := by
      rw [hEval,mul_sub,cos_sub]
      ring
    change (C • S j).eval (cos t)=_
    rw [eval_smul,smul_eq_mul,hEval]
    simp_rw [hEq]
    rw [intervalIntegral.integral_add (hCos.const_mul _) (hSin.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hZero,mul_zero,add_zero]
    exact mul_comm _ _
  · refine ⟨0,by simp,?_⟩
    simp
  · rintro a b _ _ ⟨A,hA,hAE⟩ ⟨B,hB,hBE⟩
    refine ⟨A+B,(natDegree_add_le ..).trans (max_le hA hB),?_⟩
    intro t
    rw [eval_add,hAE,hBE,←intervalIntegral.integral_add (hInt a t) (hInt b t)]
    simp_rw [eval_add,mul_add]
  · rintro a b _ ⟨B,hB,hBE⟩
    refine ⟨a • B,(natDegree_smul_le ..).trans hB,?_⟩
    intro t
    rw [eval_smul,smul_eq_mul,hBE,←intervalIntegral.integral_const_mul]
    simp only [eval_smul,smul_eq_mul,mul_left_comm]

end
end PersymmetricExtremals
