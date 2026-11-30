import PersymmetricExtremals.Jacobi.ClassicalGeometry

namespace PersymmetricExtremals.Jacobi

open Polynomial
noncomputable section

private theorem normalizedLeading_symmetric {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    endpointBinomial a n * (shiftedPolynomial a b n).leadingCoeff =
      endpointBinomial b n * (shiftedPolynomial b a n).leadingCoeff := by
  have hcoe (c d : ℝ) (hc : -1 < c) (hd : -1 < d) :
      ((shiftedPolynomial c d n).leadingCoeff : ℂ) = coefficient (c : ℂ) (d : ℂ) n n := by
    rw [leadingCoeff, shiftedPolynomial_natDegree hc hd, shiftedPolynomial_coeff]
    exact Complex.conj_eq_iff_re.mp (coefficient_conj c d n n)
  have hbin (c : ℝ) :
      (endpointBinomial c n : ℂ) = (ascPochhammer ℂ n).eval ((c : ℂ) + 1) / n.factorial := by
    unfold endpointBinomial
    push_cast
    congr 1
    clear hcoe
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [ascPochhammer_succ_eval, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one]
      rw [ih]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, hbin, hbin, hcoe _ _ ha hb, hcoe _ _ hb ha]
  unfold coefficient ordinaryHypergeometricCoefficient
  rw [show (n : ℂ) + (b : ℂ) + (a : ℂ) + 1 = (n : ℂ) + (a : ℂ) + (b : ℂ) + 1 by ring]
  have ha' := PersymmetricExtremals.Bessel.pochhammer_ne_zero (a := (a : ℂ)) (by simpa using ha) n
  have hb' := PersymmetricExtremals.Bessel.pochhammer_ne_zero (a := (b : ℂ)) (by simpa using hb) n
  field_simp

theorem classical_reflection {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) (x : ℝ) :
    (classical a b n).eval (-x) = (-1 : ℝ)^n * (classical b a n).eval x := by
  have hd : (1 - X : ℝ[X]).natDegree = 1 := by
    rw [show (1 - X : ℝ[X]) = -(X - C (1 : ℝ)) by simp, natDegree_neg, natDegree_X_sub_C]
  have hl : (1 - X : ℝ[X]).leadingCoeff = -1 := by
    rw [show (1 - X : ℝ[X]) = -(X - C (1 : ℝ)) by simp, leadingCoeff_neg,
      (monic_X_sub_C (1 : ℝ)).leadingCoeff]
  have h := congrArg leadingCoeff (shiftedPolynomial_reflection ha hb n)
  rw [leadingCoeff_comp (by rw [hd]; norm_num), hl, shiftedPolynomial_natDegree ha hb,
    leadingCoeff_mul, leadingCoeff_C] at h
  have hnz := leadingCoeff_ne_zero.mpr (shiftedPolynomial_ne_zero hb ha n)
  have he : endpointBinomial a n * (shiftedPolynomial a b n).eval 1 =
      (-1 : ℝ)^n * endpointBinomial b n := by
    apply mul_right_cancel₀ hnz
    linear_combination -endpointBinomial a n * h +
      (-1 : ℝ)^n * normalizedLeading_symmetric ha hb n
  have hr := congrArg (fun q : ℝ[X] => q.eval ((1 - x) / 2))
    (shiftedPolynomial_reflection ha hb n)
  simp only [eval_comp, eval_sub, eval_one, eval_X, eval_mul, eval_C] at hr
  have hx : (1 - -x) / 2 = 1 - (1 - x) / 2 := by ring
  rw [classical_eval, classical_eval, hx, hr, ← mul_assoc, he, mul_assoc]

end
end PersymmetricExtremals.Jacobi
