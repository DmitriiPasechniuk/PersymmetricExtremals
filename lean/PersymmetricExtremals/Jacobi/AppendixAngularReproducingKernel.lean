import PersymmetricExtremals.Jacobi.AppendixAngularPolynomialConvolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory
noncomputable section

private def cosineSequence : Polynomial.Sequence ℝ :=
  ⟨fun j => Chebyshev.T ℝ (j:ℤ), fun j => by rw [Chebyshev.degree_T,Int.natAbs_natCast]⟩

private theorem cosine_sequence_span {d : ℕ} {P : ℝ[X]} (hP : P.natDegree≤d) :
    P∈Submodule.span ℝ (cosineSequence '' Iio (d+1)) := by
  rw [cosineSequence.span_degreeLT
    (fun j _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (cosineSequence.ne_zero j))),mem_degreeLT]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP)

private theorem cosine_sequence_eval (j : ℕ) (t : ℝ) :
    (cosineSequence j).eval (cos t)=cos ((j:ℝ)*t) := by
  change (Chebyshev.T ℝ (j:ℤ)).eval (cos t)=cos ((j:ℝ)*t)
  simpa only [Int.cast_natCast] using (Chebyshev.T_real_cos t (j:ℤ))

private theorem cosine_sequence_at_one (j : ℕ) : (cosineSequence j).eval 1=1 := by
  simpa only [cos_zero,mul_zero] using cosine_sequence_eval j 0

/-- The cosine polynomial equal to the symmetric Dirichlet kernel. -/
def appendixDirichletPolynomial (L : ℕ) : ℝ[X] :=
  1+C 2*∑ j ∈ Finset.range L, cosineSequence (j+1)

theorem appendix_dirichlet_eval (L : ℕ) (s : ℝ) :
    (appendixDirichletPolynomial L).eval (cos s)=1+2*∑ j ∈ Finset.range L, cos ((j+1:ℕ)*s) := by
  simp only [appendixDirichletPolynomial,eval_add,eval_one,eval_mul,eval_C,eval_finsetSum,cosine_sequence_eval]

private theorem angular_integral_eq_twice_half {g : ℝ → ℝ} (hEven : Function.Even g) (hCont : Continuous g) :
    (∫ s in (-π)..π, g s)=2*(∫ s in (0:ℝ)..π, g s) := by
  have h := intervalIntegral.integral_comp_neg (f := g) (a := -π) (b := 0)
  simp_rw [show ∀ x : ℝ, g (-x)=g x from hEven,neg_zero,neg_neg] at h
  have h' := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hCont.intervalIntegrable (-π) 0) (hCont.intervalIntegrable 0 π)
  linarith only [h,h']

private theorem cosine_sequence_angular_inner (i j : ℕ) :
    (∫ s in (-π)..π, (cosineSequence i).eval (cos s)*(cosineSequence j).eval (cos s))=
      if i=j then if i=0 then 2*π else π else 0 := by
  let f := fun x : ℝ => (cosineSequence i).eval x*(cosineSequence j).eval x
  have hF : Continuous f := by dsimp only [f]; fun_prop
  have h := angular_integral_eq_twice_half (g := f ∘ cos) (fun x => by simp only [Function.comp_apply,cos_neg])
    (hF.comp continuous_cos)
  simp only [Function.comp_apply] at h
  change (∫ s in (-π)..π, f (cos s))=_
  rw [h,←Chebyshev.integral_measureT_eq_integral_cos (f := f)]
  change 2*(∫ x, (Chebyshev.T ℝ (i:ℤ)).eval x*(Chebyshev.T ℝ (j:ℤ)).eval x ∂Chebyshev.measureT)=_
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl]
    by_cases hi : i=0
    · subst i
      rw [ite_eq_left rfl]
      norm_cast
      rw [Chebyshev.integral_eval_T_real_mul_self_measureT_zero]
    · rw [ite_eq_right hi,Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hi]
      ring
  · rw [ite_eq_right hij,Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hij,mul_zero]

/-- The finite Dirichlet polynomial evaluates any polynomial of the same degree at (1). -/
theorem appendix_dirichlet_integral {L : ℕ} (R : ℝ[X]) (hR : R.natDegree≤L) :
    (∫ s in (-π)..π, (appendixDirichletPolynomial L).eval (cos s)*R.eval (cos s))=2*π*R.eval 1 := by
  let D := appendixDirichletPolynomial L
  have hCont (P : ℝ[X]) : Continuous (fun s : ℝ => D.eval (cos s)*P.eval (cos s)) := by fun_prop
  have hI := cosine_sequence_span hR
  change (∫ s in (-π)..π, D.eval (cos s)*R.eval (cos s))=_
  refine Submodule.span_induction (p := fun P _ =>
    (∫ s in (-π)..π, D.eval (cos s)*P.eval (cos s))=2*π*P.eval 1) ?_ ?_ ?_ ?_ hI
  · rintro _ ⟨j,hj,rfl⟩
    have hj' : j≤L := Nat.le_of_lt_succ (show j<L+1 from hj)
    have hC (k : ℕ) : Continuous (fun s : ℝ => (cosineSequence (k+1)).eval (cos s)*
        (cosineSequence j).eval (cos s)) := by fun_prop
    have hSum : Continuous (fun s : ℝ => ∑ k ∈ Finset.range L,
        (cosineSequence (k+1)).eval (cos s)*(cosineSequence j).eval (cos s)) :=
      continuous_finsetSum _ (fun k _ => hC k)
    have hJ : Continuous (fun s : ℝ => (cosineSequence j).eval (cos s)) := by fun_prop
    have hEq (s : ℝ) : D.eval (cos s)*(cosineSequence j).eval (cos s)=
        (cosineSequence j).eval (cos s)+2*∑ k ∈ Finset.range L,
          (cosineSequence (k+1)).eval (cos s)*(cosineSequence j).eval (cos s) := by
      simp only [D,appendixDirichletPolynomial,eval_add,eval_one,eval_mul,eval_C,eval_finsetSum]
      rw [add_mul,one_mul,mul_assoc,Finset.sum_mul]
    simp_rw [hEq]
    have h2 : IntervalIntegrable (fun s => 2*∑ k ∈ Finset.range L,
        (cosineSequence (k+1)).eval (cos s)*(cosineSequence j).eval (cos s)) volume (-π) π :=
      (continuous_const.mul hSum).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hJ.intervalIntegrable _ _) h2,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum
        (fun i _ => (hC i).intervalIntegrable _ _),cosine_sequence_at_one,mul_one]
    have hJ' := cosine_sequence_angular_inner 0 j
    have hZero (s : ℝ) : (cosineSequence 0).eval (cos s)=1 := by simp [cosine_sequence_eval]
    simp_rw [hZero,one_mul] at hJ'
    rw [hJ']
    simp_rw [cosine_sequence_angular_inner]
    by_cases hj₀ : j=0
    · subst j
      simp
    · rw [ite_eq_right (Ne.symm hj₀),zero_add,Finset.sum_eq_single (j-1)]
      · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj₀),ite_eq_left rfl,ite_eq_right hj₀]
      · intro k _ hk
        exact ite_eq_right (fun he => hk (by omega))
      · intro h
        exfalso
        exact h (Finset.mem_range.mpr (by omega))
  · simp
  · intro P Q _ _ hP hQ
    simp_rw [eval_add,mul_add]
    rw [intervalIntegral.integral_add ((hCont P).intervalIntegrable _ _) ((hCont Q).intervalIntegrable _ _),
      hP,hQ]
  · intro a P _ hP
    simp only [eval_smul,smul_eq_mul]
    simp_rw [mul_left_comm (D.eval (cos _)) a,intervalIntegral.integral_const_mul,hP]
    ring

/-- A compact formula for the reproducing kernel with a polynomial cosine envelope. -/
def appendixAngularReproductionKernel (m : ℕ) (E : ℝ[X]) (s : ℝ) : ℝ :=
  (appendixDirichletPolynomial (m+E.natDegree)).eval (cos s)*E.eval (cos s)/(2*π)

/-- Multiplying by a low-degree cosine envelope of value one at the origin preserves exact reproduction. -/
theorem appendix_angular_exact_reproduction {m : ℕ} (E P : ℝ[X]) (hE : E.eval 1=1)
    (hP : P.natDegree≤m) (t : ℝ) :
    (∫ s in (-π)..π, appendixAngularReproductionKernel m E s*P.eval (cos (t-s)))=P.eval (cos t) := by
  let K := appendixAngularReproductionKernel m E
  have hK : Continuous K := by
    change Continuous (fun s => (appendixDirichletPolynomial (m+E.natDegree)).eval (cos s)*E.eval (cos s)/(2*π))
    fun_prop
  have hI (Q : ℝ[X]) : Continuous (fun s : ℝ => K s*Q.eval (cos (t-s))) := by fun_prop
  change (∫ s in (-π)..π, K s*P.eval (cos (t-s)))=_
  refine Submodule.span_induction (p := fun Q _ =>
    (∫ s in (-π)..π, K s*Q.eval (cos (t-s)))=Q.eval (cos t)) ?_ ?_ ?_ ?_ (cosine_sequence_span hP)
  · rintro _ ⟨j,hj,rfl⟩
    have hj' : j≤m := Nat.le_of_lt_succ (show j<m+1 from hj)
    have hDeg : (E*cosineSequence j).natDegree≤m+E.natDegree := by
      refine (natDegree_mul_le ..).trans ?_
      rw [cosineSequence.natDegree_eq,add_comm]
      exact Nat.add_le_add_right hj' _
    have h := appendix_dirichlet_integral (E*cosineSequence j) hDeg
    rw [eval_mul,hE,cosine_sequence_at_one,mul_one,mul_one] at h
    have hC : (∫ s in (-π)..π, K s*cos ((j:ℝ)*s))=1 := by
      simp_rw [← cosine_sequence_eval j]
      have hEq (s : ℝ) : K s*(cosineSequence j).eval (cos s)=
          (2*π)⁻¹*((appendixDirichletPolynomial (m+E.natDegree)).eval (cos s)*
            (E*cosineSequence j).eval (cos s)) := by
        dsimp only [K,appendixAngularReproductionKernel]
        rw [eval_mul]
        ring
      simp_rw [hEq,intervalIntegral.integral_const_mul,h]
      exact inv_mul_cancel₀ (by positivity)
    have hS : (∫ s in (-π)..π, K s*sin ((j:ℝ)*s))=0 := by
      apply appendix_integral_odd_symmetric
      intro s
      change K (-s)*sin ((j:ℝ)*(-s))= -(K s*sin ((j:ℝ)*s))
      simp only [K,appendixAngularReproductionKernel,cos_neg,mul_neg,sin_neg]
    have hCcont : Continuous (fun s : ℝ => K s*cos ((j:ℝ)*s)) := by fun_prop
    have hScont : Continuous (fun s : ℝ => K s*sin ((j:ℝ)*s)) := by fun_prop
    simp_rw [cosine_sequence_eval,mul_sub,cos_sub,mul_add]
    simp_rw [show ∀ s : ℝ, K s*(cos ((j:ℝ)*t)*cos ((j:ℝ)*s))=
      cos ((j:ℝ)*t)*(K s*cos ((j:ℝ)*s)) by intro; ring,
      show ∀ s : ℝ, K s*(sin ((j:ℝ)*t)*sin ((j:ℝ)*s))=
      sin ((j:ℝ)*t)*(K s*sin ((j:ℝ)*s)) by intro; ring]
    have hCI : IntervalIntegrable (fun s => cos ((j:ℝ)*t)*(K s*cos ((j:ℝ)*s))) volume (-π) π :=
      (continuous_const.mul hCcont).intervalIntegrable _ _
    have hSI : IntervalIntegrable (fun s => sin ((j:ℝ)*t)*(K s*sin ((j:ℝ)*s))) volume (-π) π :=
      (continuous_const.mul hScont).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hCI hSI,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,hC,hS,mul_one,mul_zero,add_zero]
  · simp
  · intro P Q _ _ hP hQ
    simp_rw [eval_add,mul_add]
    rw [intervalIntegral.integral_add ((hI P).intervalIntegrable _ _) ((hI Q).intervalIntegrable _ _),hP,hQ]
  · intro a P _ hP
    simp only [eval_smul,smul_eq_mul]
    have hEq (s : ℝ) : K s*(a*P.eval (cos (t-s)))=a*(K s*P.eval (cos (t-s))) := by ring
    simp_rw [hEq,intervalIntegral.integral_const_mul,hP]

end
end PersymmetricExtremals
