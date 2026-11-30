import PersymmetricExtremals.Chains.Packing.MatrixError

/-! The geometric `Representation` and its spreading density are those of
`PersymmetricExtremals.Chains`. Only the mass-one estimates are generalized here. No prescribed
characteristic polynomial or irreducibility hypothesis is needed.
-/

namespace PersymmetricExtremals.Packing
noncomputable section
open PersymmetricExtremals.Chains PersymmetricExtremals.Chains.Continuum PersymmetricExtremals.Chains.Packing
open MeasureTheory Real Set
open scoped BigOperators

variable {N : ℕ} {J : Jacobi N} {gap : ℝ}

/-- The scaled resolvent trace, without the Chebyshev mass-one specialization.
-/
def mass (J : Jacobi N) : ℝ := Matrix.trace J.green / (N : ℝ)^2

/-- A nonempty represented matrix has strictly positive scaled trace.
-/
theorem mass_pos (P : Representation J.green gap) (hN : 0 < N) : 0 < mass J := by
  apply div_pos _ (pow_pos (Nat.cast_pos.mpr hN) 2)
  exact Finset.sum_pos' (fun i _ => (P.diagonal_pos i).le)
    ⟨⟨0, hN⟩, Finset.mem_univ _, P.diagonal_pos _⟩

/-- The atomic weights have total mass μ rather than one.
-/
theorem atomic_mass :
    (∑ i : Fin N, PersymmetricExtremals.Chains.Packing.Jacobi.atomicWeight J i) = mass J := by
  unfold PersymmetricExtremals.Chains.Packing.Jacobi.atomicWeight mass
  rw [← Finset.sum_div]
  rfl

/-- Separating irreducible blocks gives an atomic matrix error e⁻ᵍNμ.
-/
theorem atomic_matrix_traceBound (P : Representation J.green gap) (hN : 0 < N) :
    TraceBound (Matrix.toEuclideanCLM (𝕜 := ℝ) J.normalizedGreen -
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (atomicMatrix (PersymmetricExtremals.Chains.Packing.Jacobi.atomicWeight J) P.point))
      (exp (-gap) * (N : ℝ) * mass J) := by
  -- Sum the entry errors and bound the squared sum of square-root weights by finite Cauchy--Schwarz.
  rw [← map_sub]
  apply (matrix_traceBound _).mono
  let w := PersymmetricExtremals.Chains.Packing.Jacobi.atomicWeight J
  have hw (i : Fin N) : 0 ≤ w i := div_nonneg (P.diagonal_pos i).le (sq_nonneg _)
  have hm : (∑ i, w i) = mass J := atomic_mass
  have hs : (∑ i, sqrt (w i))^2 ≤ (N : ℝ) * mass J := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _i : Fin N => (1 : ℝ))
      (fun i => sqrt (w i))
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one, sq_sqrt (hw _), hm] using h
  calc
    (∑ i, ∑ j, |(J.normalizedGreen - atomicMatrix w P.point) i j|) ≤
        ∑ i, ∑ j, exp (-gap) * sqrt (w i) * sqrt (w j) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => P.atomic_entry_error hN i j))
    _ = exp (-gap) * (∑ i, sqrt (w i))^2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]
      ring
    _ ≤ exp (-gap) * ((N : ℝ) * mass J) :=
      mul_le_mul_of_nonneg_left hs (exp_pos _).le
    _ = _ := by ring

end
end PersymmetricExtremals.Packing
