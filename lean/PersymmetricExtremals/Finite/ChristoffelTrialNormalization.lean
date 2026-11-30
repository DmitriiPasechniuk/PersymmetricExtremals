import PersymmetricExtremals.Finite.ChristoffelVariational

namespace PersymmetricExtremals.Finite.DiscreteMeasure

open Polynomial InnerProductSpace
noncomputable section

theorem polynomialSquareMass_smul {n : ℕ} (M : DiscreteMeasure (n+1)) (r : ℝ) (P : ℝ[X]) :
    M.polynomialSquareMass (r • P)=r^2*M.polynomialSquareMass P := by
  unfold polynomialSquareMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_smul,smul_eq_mul,mul_pow]
  ring

/-- Normalize a trial polynomial whose evaluation at the prescribed point is
close to one, and apply the finite Christoffel variational principle. -/
theorem christoffel_le_trial_mass_of_value_near_one {n m : ℕ} (M : DiscreteMeasure (n+1))
    (hm : 0<m) (hmN : m≤n+1) (y : ℝ) (P : ℝ[X]) (hDegree : P.natDegree<m)
    {e : ℝ} (he : 0≤e) (heSmall : e≤1/2) (hValue : |P.eval y-1|≤e) :
    M.christoffelValue m y≤(1+10*e)*M.polynomialSquareMass P := by
  let r := P.eval y
  let Q : ℝ[X] := r⁻¹ • P
  have hLow : (1/2:ℝ)≤r := by
    have h := (neg_le_abs (r-1)).trans hValue
    linarith only [h,heSmall]
  have hHigh : r≤3/2 := by
    have h := (le_abs_self (r-1)).trans hValue
    linarith only [h,heSmall]
  have hr : 0<r := (by norm_num : (0:ℝ)<1/2).trans_le hLow
  have hSquare : (1/4:ℝ)≤r^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hLow 2
    norm_num at h
    exact h
  have hNormDiff : |(r⁻¹)^2-1|≤10*e := by
    have hIdentity : (r⁻¹)^2-1= -((r-1)*(r+1))/r^2 := by
      field_simp [hr.ne']
      ring
    rw [hIdentity,abs_div,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg r)]
    have hRp : |r+1|≤5/2 := by
      rw [abs_of_nonneg (by positivity : 0≤r+1)]
      linarith only [hHigh]
    calc
      _ ≤ e*(5/2)/r^2 := div_le_div_of_nonneg_right (mul_le_mul hValue hRp (abs_nonneg _) he) (sq_nonneg _)
      _ ≤ e*(5/2)/(1/4) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hSquare
      _ = _ := by ring
  have hFactor : (r⁻¹)^2≤1+10*e := by
    have h := (le_abs_self ((r⁻¹)^2-1)).trans hNormDiff
    linarith only [h]
  have hDegree' : Q.natDegree<m := (natDegree_smul_le ..).trans_lt hDegree
  have hValue' : Q.eval y=1 := by
    change (r⁻¹ • P).eval y=1
    rw [eval_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hr.ne'
  have hMass : M.polynomialSquareMass Q=(r⁻¹)^2*M.polynomialSquareMass P :=
    M.polynomialSquareMass_smul r⁻¹ P
  have hP : 0≤M.polynomialSquareMass P := Finset.sum_nonneg
    (fun i _ => mul_nonneg (M.positive i).le (sq_nonneg _))
  calc
    _ ≤ M.polynomialSquareMass Q :=
      (M.christoffel_minimizer hm hmN y).1.2 ⟨Q,hDegree',hValue',rfl⟩
    _ = (r⁻¹)^2*M.polynomialSquareMass P := hMass
    _ ≤ _ := mul_le_mul_of_nonneg_right hFactor hP

end
end PersymmetricExtremals.Finite.DiscreteMeasure
