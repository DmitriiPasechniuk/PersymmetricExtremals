import PersymmetricExtremals.Finite.MatrixEncoding
import PersymmetricExtremals.Finite.Reversal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace PersymmetricExtremals.Finite.CosineModel

open PersymmetricExtremals.Chains Matrix

noncomputable section

/-- The number of vertices in the article is `n+1`. The sine lattice
runs up to `n + γ + d`. -/
def size (n : ℕ) (γ d : ℝ) : ℝ := n + γ + d

def step (n : ℕ) (γ d : ℝ) : ℝ := Real.pi / size n γ d

def center (γ d : ℝ) : ℝ := (γ + d) / 2

def sine (n : ℕ) (γ d s : ℝ) : ℝ := Real.sin (s * step n γ d)

def B (n : ℕ) (γ d : ℝ) (m : ℕ) : ℝ :=
  let v := center γ d
  sine n γ d (m + γ + 1/2) * sine n γ d (m + 2*v) /
    (sine n γ d (m + v) * sine n γ d (m + v + 1/2))

def C (n : ℕ) (γ d : ℝ) (m : ℕ) : ℝ :=
  let v := center γ d
  sine n γ d m * sine n γ d (m + d - 1/2) /
    (sine n γ d (m + v - 1/2) * sine n γ d (m + v))

variable {n : ℕ} {γ d : ℝ}

theorem size_pos (hγ : 0 < γ) (hd : 0 < d) : 0 < size n γ d := by
  unfold size
  positivity

theorem step_pos (hγ : 0 < γ) (hd : 0 < d) : 0 < step n γ d :=
  div_pos Real.pi_pos (size_pos hγ hd)

theorem size_mul_step (hγ : 0 < γ) (hd : 0 < d) :
    size n γ d * step n γ d = Real.pi := by
  unfold step
  field_simp [(size_pos (n := n) hγ hd).ne']

theorem sine_pos (hγ : 0 < γ) (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) (hs' : s < size n γ d) : 0 < sine n γ d s := by
  unfold sine
  apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hs (step_pos hγ hd))
  rw [← size_mul_step (n := n) hγ hd]
  exact mul_lt_mul_of_pos_right hs' (step_pos hγ hd)

theorem sine_reflect (hγ : 0 < γ) (hd : 0 < d) (s : ℝ) :
    sine n γ d (size n γ d - s) = sine n γ d s := by
  simp only [sine, sub_mul, size_mul_step hγ hd, Real.sin_pi_sub]

@[simp] theorem C_zero : C n γ d 0 = 0 := by simp [C, sine]

theorem B_last (hγ : 0 < γ) (hd : 0 < d) : B n γ d n = 0 := by
  unfold B
  dsimp only
  rw [show (n : ℝ) + 2 * center γ d = size n γ d by unfold center size; ring]
  simp [sine, size_mul_step hγ hd]

theorem B_pos (hγ : 0 < γ) (hd : 0 < d) {m : ℕ} (hm : m < n) :
    0 < B n γ d m := by
  have hm' : (m : ℝ) + 1 ≤ n := by
    exact_mod_cast (show m + 1 ≤ n from hm)
  have hm₀ : (0 : ℝ) ≤ m := by positivity
  unfold B
  dsimp only
  refine div_pos (mul_pos (sine_pos hγ hd ?_ ?_) (sine_pos hγ hd ?_ ?_))
    (mul_pos (sine_pos hγ hd ?_ ?_) (sine_pos hγ hd ?_ ?_)) <;>
    (try simp only [center, size]) <;> linarith

theorem C_pos (hγ : 0 < γ) (hd : 0 < d) {m : ℕ} (hm₀ : 0 < m) (hm : m ≤ n) :
    0 < C n γ d m := by
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm₀)
  unfold C
  dsimp only
  refine div_pos (mul_pos (sine_pos hγ hd ?_ ?_) (sine_pos hγ hd ?_ ?_))
    (mul_pos (sine_pos hγ hd ?_ ?_) (sine_pos hγ hd ?_ ?_)) <;>
    (try simp only [center, size]) <;> linarith

theorem B_reflect (hγ : 0 < γ) (hd : 0 < d) {m : ℕ} (hm : m ≤ n) :
    B n γ d (n-m) = C n γ d m := by
  have hm' : ((n-m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub hm
  unfold B C
  dsimp only
  rw [hm',
    show (n : ℝ) - m + γ + 1/2 = size n γ d - (m+d-1/2) by unfold size; ring,
    show (n : ℝ) - m + 2*center γ d = size n γ d - m by unfold size center; ring,
    show (n : ℝ) - m + center γ d + 1/2 = size n γ d - (m+center γ d-1/2) by
      unfold size center; ring,
    show (n : ℝ) - m + center γ d = size n γ d - (m+center γ d) by unfold size center; ring]
  simp only [sine_reflect hγ hd]
  rw [mul_comm (sine n γ d (m + d - 1 / 2)), mul_comm (sine n γ d (m + center γ d))]

theorem C_reflect (hγ : 0 < γ) (hd : 0 < d) {m : ℕ} (hm : m ≤ n) :
    C n γ d (n-m) = B n γ d m := by
  have h := B_reflect hγ hd (show n-m ≤ n from Nat.sub_le ..)
  rwa [show n-(n-m) = m by omega, eq_comm] at h

def topNode (n : ℕ) (γ d : ℝ) : ℝ := Real.cos (γ * step n γ d)

/-- The concrete cosine Jacobi matrix with the paper's coefficients. -/
def model (n : ℕ) (γ d : ℝ) (hγ : 0 < γ) (hd : 0 < d) : Jacobi (n+1) where
  data := {
    b := fun m => if m ≤ n then topNode n γ d - (B n γ d m + C n γ d m) / 2 else 0
    aSq := fun m => if 0 < m ∧ m ≤ n then B n γ d (m-1) * C n γ d m / 4 else 0 }
  coupling_nonneg m := by
    dsimp
    split_ifs with hm
    · exact (div_pos (mul_pos (B_pos hγ hd (by omega)) (C_pos hγ hd hm.1 hm.2)) (by norm_num)).le
    · exact le_rfl
  coupling_zero := by simp
  diagonal_tail m hm := by simp [show ¬ m ≤ n by omega]
  coupling_tail m hm := by simp [show ¬ m ≤ n by omega]

theorem model_irreducible (hγ : 0 < γ) (hd : 0 < d) : (model n γ d hγ hd).Irreducible := by
  intro m hm hm'
  have hmn : m ≤ n := by omega
  change 0 < (if 0 < m ∧ m ≤ n then B n γ d (m-1) * C n γ d m / 4 else 0)
  rw [ite_eq_left ⟨hm, hmn⟩]
  exact div_pos (mul_pos (B_pos hγ hd (by omega)) (C_pos hγ hd hm hmn)) (by norm_num)

theorem model_diagonal (hγ : 0 < γ) (hd : 0 < d) (m : Fin (n+1)) :
    (model n γ d hγ hd).matrix m m = topNode n γ d - (B n γ d m + C n γ d m) / 2 := by
  have hm : m.val ≤ n := by omega
  simp [Jacobi.matrix, PersymmetricExtremals.Operators.JacobiData.matrix_apply, model, hm]

theorem model_upper (hγ : 0 < γ) (hd : 0 < d) (m : Fin n) :
    (model n γ d hγ hd).matrix m.castSucc m.succ =
      Real.sqrt (B n γ d m * C n γ d (m+1)) / 2 := by
  have hm : m.val + 1 ≤ n := by omega
  have hne : m.castSucc ≠ m.succ := by
    intro h
    have he := congrArg Fin.val h
    simp at he
  simp only [Jacobi.matrix, PersymmetricExtremals.Operators.JacobiData.matrix_apply,
    hne, Fin.val_castSucc, Fin.val_succ, Nat.zero_add, Nat.add_sub_cancel, ite_true, ite_false, model]
  rw [ite_eq_left (show 0 < m.val + 1 ∧ m.val + 1 ≤ n from ⟨by omega, hm⟩)]
  rw [Real.sqrt_div (show 0 ≤ B n γ d m * C n γ d (m+1) by
    exact (mul_pos (B_pos hγ hd m.isLt) (C_pos hγ hd (by omega) hm)).le)]
  norm_num

theorem model_persymmetric (hγ : 0 < γ) (hd : 0 < d) :
    (model n γ d hγ hd).matrix.submatrix Fin.rev Fin.rev = (model n γ d hγ hd).matrix := by
  rw [← reverse_matrix]
  apply congrArg Jacobi.matrix
  apply Jacobi.ext
  refine congrArg₂ PersymmetricExtremals.Operators.JacobiData.mk ?_ ?_
  · funext m
    by_cases hm : m ≤ n
    · change (if m < n+1 then (if n+1-1-m ≤ n then
          topNode n γ d - (B n γ d (n+1-1-m) + C n γ d (n+1-1-m))/2 else 0) else 0) =
        if m ≤ n then topNode n γ d - (B n γ d m + C n γ d m)/2 else 0
      rw [Nat.add_sub_cancel, ite_eq_left (by omega), ite_eq_left (Nat.sub_le ..), ite_eq_left hm,
        B_reflect hγ hd hm, C_reflect hγ hd hm, add_comm (C n γ d m)]
    · rw [ite_eq_right (by omega), ite_eq_right hm]
  · funext m
    by_cases hm : 0 < m ∧ m ≤ n
    · have hshift : n+1-m-1 = n-m := by omega
      have hm' : n+1-m = n-(m-1) := by omega
      change (if 0 < m ∧ m < n+1 then
        (if 0 < n+1-m ∧ n+1-m ≤ n then B n γ d (n+1-m-1) * C n γ d (n+1-m) / 4 else 0)
        else 0) = if 0 < m ∧ m ≤ n then B n γ d (m-1) * C n γ d m / 4 else 0
      rw [ite_eq_left ⟨hm.1, by omega⟩, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hm, hshift, hm',
        B_reflect hγ hd hm.2, C_reflect hγ hd (by omega), mul_comm (C n γ d m)]
    · rw [ite_eq_right (by omega), ite_eq_right hm]

end
end PersymmetricExtremals.Finite.CosineModel
