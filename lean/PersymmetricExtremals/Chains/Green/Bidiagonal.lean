import PersymmetricExtremals.Chains.Finite.Basic

/-! Positive diagonal entries make the lower bidiagonal factor unique.
-/
namespace PersymmetricExtremals.Chains.Bidiagonal
noncomputable section
open scoped BigOperators Matrix
variable {N : ℕ}

/-- A lower bidiagonal matrix; the subdiagonal is indexed by its destination row. -/
def matrix (d l : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ := fun i j =>
  (if i = j then d i else 0) + (if j.val+1 = i.val then l i else 0)

/-- The identity `(∑ k : Fin N, matrix d l i k * f k) = d i*f i + if h : 0 < i.val then l i*f
⟨i.val-1,by omega⟩ else 0`.
-/
theorem row_mul (d l : Fin N → ℝ) (i : Fin N) (f : Fin N → ℝ) :
    (∑ k : Fin N, matrix d l i k * f k) = d i*f i +
      if h : 0 < i.val then l i*f ⟨i.val-1,by omega⟩ else 0 := by
  simp only [matrix, add_mul, Finset.sum_add_distrib]
  have hd : (∑ k : Fin N, (if i = k then d i else 0)*f k) = d i*f i := by
    simp [ite_mul]
  rw [hd]
  congr 1
  by_cases hi : 0 < i.val
  · simp only [hi, dite_true]
    let p : Fin N := ⟨i.val-1,by omega⟩
    have he (k : Fin N) : k.val+1 = i.val ↔ k = p := by
      rw [Fin.ext_iff]
      change k.val+1 = i.val ↔ k.val = i.val-1
      omega
    simp only [he, ite_mul, zero_mul]
    simp [p]
  · have he (k : Fin N) : ¬k.val+1 = i.val := by omega
    simp [hi, he]

/-- The identity `(matrix d l * (matrix d l)ᵀ) i j = if i = j then d i^2 + (if 0 < i.val then l
i^2 else 0) else if i.val+1 = j.val then d i*l j else if j.val+1 = i.val then l i*d j else 0`.
-/
theorem mul_transpose_apply (d l : Fin N → ℝ) (i j : Fin N) :
    (matrix d l * (matrix d l)ᵀ) i j =
      if i = j then d i^2 + (if 0 < i.val then l i^2 else 0)
      else if i.val+1 = j.val then d i*l j
      else if j.val+1 = i.val then l i*d j else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [row_mul]
  by_cases hi : 0 < i.val
  · simp only [hi, dite_true]
    have hp : i.val-1+1 = i.val := by omega
    have he : j = (⟨i.val-1,by omega⟩ : Fin N) ↔ j.val+1 = i.val := by
      rw [Fin.ext_iff]
      change j.val = i.val-1 ↔ j.val+1 = i.val
      omega
    simp only [matrix, hp, he]
    by_cases hij : i = j
    · subst j
      simp [pow_two]
    · have hji : j ≠ i := Ne.symm hij
      have hv : i.val ≠ j.val := fun he => hij (Fin.ext he)
      by_cases ha : i.val+1 = j.val
      · have hb : ¬j.val+1 = i.val := by omega
        simp [hij,hji,hv,ha,hb]
      · by_cases hb : j.val+1 = i.val
        · simp [hij,hji,hv,ha,hb]
        · simp [hij,hji,hv,ha,hb]
  · simp only [hi, dite_false]
    have hb : ¬j.val+1 = i.val := by omega
    simp only [matrix]
    by_cases hij : i = j
    · subst j; simp [pow_two]
    · by_cases ha : i.val+1 = j.val
      · simp [hij, Ne.symm hij, ha]
      · simp [hij, Ne.symm hij, ha, hb]

end
end PersymmetricExtremals.Chains.Bidiagonal
