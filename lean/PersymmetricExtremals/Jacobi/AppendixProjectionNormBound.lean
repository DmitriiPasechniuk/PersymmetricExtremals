import PersymmetricExtremals.Jacobi.AppendixCanonicalOrthonormalPolynomial

namespace PersymmetricExtremals

open Polynomial Real PersymmetricExtremals.Finite.CosineModel
noncomputable section

variable {β : ℝ} (hβ : -1<β) {n : ℕ}

/-- The unnormalized spectral mass is bounded independently of size. -/
theorem appendix_raw_mass_uniform_upper (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, appendixRawMass hβ n≤C := by
  obtain ⟨D,_,h⟩ := appendix_gap_ratio_uniform hβ
  refine ⟨exp D,exp_pos _,?_⟩
  intro n
  let w (i : Fin (n+1)) := appendixPolynomialWeight hβ i
  have hw (i : Fin (n+1)) : 0<w i :=
    (Finite.spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).property.1 i
  have hSum : (∑ i, w i)=1 :=
    (Finite.spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).property.2
  calc
    _ ≤ ∑ i, w i*exp D := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h n i).2 (hw i).le
    _ = _ := by rw [←Finset.sum_mul,hSum,one_mul]

/-- The same projected polynomial formula controls values and derivatives. -/
theorem appendix_projected_functional_bound (i : Fin (n+1)) (F : ℝ[X] →ₗ[ℝ] ℝ) {A : ℝ}
    (hTop : |F (shiftedModelPolynomial hβ n i)|≤A)
    (hEarlier : ∀ j : Fin i.val, |F (shiftedModelPolynomial hβ n (appendixEarlierDegree i j))|≤A) :
    let Z := appendixRawMass hβ n
    let σ := appendixGramSigma hβ i
    let s := ∑ j : Fin i.val, |appendixProjectionRow hβ i j|
    |F ((appendixTargetMeasure hβ n).orthogonalPolynomial i)|≤(sqrt Z/sqrt σ)*A*(1+s) := by
  let Z := appendixRawMass hβ n
  let σ := appendixGramSigma hβ i
  let p := shiftedModelPolynomial hβ n
  let x := appendixProjectionRow hβ i
  let s := ∑ j : Fin i.val, |x j|
  let g (j : Fin i.val) := F (p (appendixEarlierDegree i j))
  have hA : 0≤A := (abs_nonneg _).trans hTop
  have hZ : 0≤sqrt Z := sqrt_nonneg _
  have hσ : 0≤(sqrt σ)⁻¹ := inv_nonneg.mpr (sqrt_nonneg _)
  have hE : |F (p i)-(∑ j : Fin i.val, x j*g j)|≤A*(1+s) := by
    have hSum : |∑ j : Fin i.val, x j*g j|≤A*s := by
      calc
        _ ≤ ∑ j : Fin i.val, |x j*g j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin i.val, A*|x j| := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul,mul_comm (A:ℝ)]
          exact mul_le_mul_of_nonneg_left (hEarlier j) (abs_nonneg _)
        _ = _ := (Finset.mul_sum _ _ _).symm
    exact ((abs_sub _ _).trans (add_le_add hTop hSum)).trans_eq (by ring)
  rw [appendix_canonical_orthonormal_polynomial,sqrt_inv,inv_inv,appendixRawOrthonormalPolynomial,
    appendixProjectionResidual]
  simp only [map_smul,map_sub,map_sum,smul_eq_mul]
  change |sqrt Z*((sqrt σ)⁻¹*(F (p i)-(∑ j, x j*g j)))|≤(sqrt Z/sqrt σ)*A*(1+s)
  rw [abs_mul,abs_mul,abs_of_nonneg hZ,abs_of_nonneg hσ]
  calc
    _ ≤ sqrt Z*((sqrt σ)⁻¹*(A*(1+s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hσ) hZ
    _ = _ := by ring

end
end PersymmetricExtremals
