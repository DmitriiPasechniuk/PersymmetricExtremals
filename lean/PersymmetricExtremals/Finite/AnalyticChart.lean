import PersymmetricExtremals.Finite.LogWeights

/-! Analytic dependence is proved for the reconstructed matrix and its
resolvent energy. The proof uses analytic Gram--Schmidt and spectral
reconstruction.
Source: mathlib analytic calculus and the finite spectral theorem.
-/
namespace PersymmetricExtremals.Finite
noncomputable section
open PersymmetricExtremals.Operators PersymmetricExtremals.Chains Polynomial InnerProductSpace Matrix
open scoped BigOperators InnerProductSpace
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (S : Nodes (n+1))

/-- Weighted monomial evaluation varies analytically with the logarithmic weights.
-/
theorem monomial_analytic (ell : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    AnalyticAt ℝ (fun v => (S.measure (logWeights S v)).evaluate (X^i.val)) ell := by
  have hc : AnalyticAt ℝ (fun v : Fin (n+1) → ℝ => fun k : Fin (n+1) =>
      Real.sqrt ((logWeights S v).val k) * (X^i.val : ℝ[X]).eval (S.value k)) ell := by
    apply AnalyticAt.pi
    intro k
    have h := (AnalyticGram.sqrt_analytic ((logWeights S ell).property.1 k)).comp
      (f := fun v => (logWeights S v).val k) (logWeights_analytic S ell k)
    exact h.mul analyticAt_const
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).symm.analyticAt _).comp hc

/-- The canonical orthonormal polynomial vectors vary analytically.
-/
theorem polynomialBasis_analytic (ell : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    AnalyticAt ℝ (fun v => (S.measure (logWeights S v)).polynomialBasis i) ell := by
  -- Independence holds at every parameter, so the chosen orthonormal basis is normalized Gram--Schmidt.
  have hi (v : Fin (n+1) → ℝ) : LinearIndependent ℝ
      (fun j : Fin (n+1) => (S.measure (logWeights S v)).evaluate (X^j.val)) :=
    (S.measure (logWeights S v)).evaluate_linearIndependent _ (fun _ => by simp)
      (fun _ => by simp)
  have h := AnalyticGram.normalized_analytic
    (fun v j => (S.measure (logWeights S v)).evaluate (X^j.val)) (monomial_analytic S ell) (hi ell) i
  have he (v : Fin (n+1) → ℝ) : (S.measure (logWeights S v)).polynomialBasis i =
      gramSchmidtNormed ℝ (fun j : Fin (n+1) =>
        (S.measure (logWeights S v)).evaluate (X^j.val)) i := by
    exact gramSchmidtOrthonormalBasis_apply (by simp) ((gramSchmidtNormed_linearIndependent (hi v)).ne_zero i)
  simpa only [he] using h

/-- Individual spectral matrix entries are real-analytic functions of logarithmic weights.
-/
theorem eigenvectors_analytic (ell : Fin (n+1) → ℝ) (i k : Fin (n+1)) :
    AnalyticAt ℝ (fun v => (S.measure (logWeights S v)).eigenvectors i k) ell := by
  have h := polynomialBasis_analytic S ell i
  exact (((ContinuousLinearMap.proj (R := ℝ) k).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).toContinuousLinearMap).analyticAt _).comp h

/-- The resolvent diagonal in any orthogonal spectral basis.
-/
theorem green_diagonal_spectral {N : ℕ} (J : Jacobi N) (B : SpectralBasis J.matrix)
    (h : ∀ k, 1-B.eigenvalues k ≠ 0) (i : Fin N) :
    J.green i i = ∑ k, B.Q i k^2 / (1-B.eigenvalues k) := by
  -- Conjugate the diagonal inverse back to physical coordinates before evaluating its diagonal.
  have he : J.green = B.Q * Matrix.diagonal (fun k => (1-B.eigenvalues k)⁻¹) * B.Qᵀ := by
    apply B.coordinates_injective
    rw [show B.coordinates J.green = Matrix.diagonal (fun k => (1-B.eigenvalues k)⁻¹) from
      SpectralCoordinates.coordinates_resolvent B h]
    simp only [SpectralBasis.coordinates, ← Matrix.mul_assoc, B.transpose_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, B.transpose_mul, Matrix.mul_one]
  rw [he, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The finite Green energy expressed in logarithmic spectral coordinates.
-/
def logEnergy (ell : Fin (n+1) → ℝ) : ℝ := (logFiber S ell).val.energy

/-- The energy in logarithmic coordinates is real-analytic everywhere.
-/
theorem logEnergy_analytic (hne : ∀ i, S.value i ≠ 1) (ell : Fin (n+1) → ℝ) : AnalyticAt ℝ (logEnergy S) ell := by
  -- Identify the Green energy with a finite spectral expression before applying analytic calculus.
  have he (v : Fin (n+1) → ℝ) : logEnergy S v =
      ∑ i : Fin (n+1), (∑ k : Fin (n+1),
        (S.measure (logWeights S v)).eigenvectors i k^2 / (1-S.value k))^2 := by
    unfold logEnergy Jacobi.energy
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact green_diagonal_spectral _ (S.measure (logWeights S v)).reconstructedBasis
      (fun k => sub_ne_zero.mpr (hne k).symm) i
  change AnalyticAt ℝ (fun v => logEnergy S v) ell
  simp_rw [he]
  apply Finset.analyticAt_fun_sum
  intro i _
  apply AnalyticAt.pow
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((eigenvectors_analytic S ell i k).pow 2).div analyticAt_const
    (sub_ne_zero.mpr (hne k).symm)

end
end PersymmetricExtremals.Finite
