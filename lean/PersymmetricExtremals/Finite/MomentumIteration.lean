import PersymmetricExtremals.Finite.Recurrence

/-! The recurrence (1.5) as a gradient method with momentum. For a Hessian `H` with spectral
interval `[μ, L]`, the affine image `X = η - sH`, `η = (L+μ)/(L-μ)`, `s = 2/(L-μ)`, sends `μ`
to `1` and `L` to `-1`. Dividing `P_i` by its scalar value at `η` gives the error polynomial of
the method with step sizes `s q_i/q_{i+1}` and momentum coefficients `a_i^2 q_{i-1}/q_{i+1}`.
-/
namespace PersymmetricExtremals

open Operators Polynomial Matrix
open scoped BigOperators

noncomputable section

/-- On a closed fibre, every leading recurrence value at a point `η ≥ 1` is positive for the
steps `i ≤ n`: the leading block of `ηI - J` is positive definite. -/
theorem closedFiber_leading_value_pos {β : ℝ} (hβ : -1 < β) {n : ℕ} (J : closedFiber β hβ n)
    {η : ℝ} (hη : 1 ≤ η) {i : ℕ} (hi : i ≤ n) :
    0 < chainTransfer J.val.data (fun _ => η) i := by
  classical
  have hA : (Matrix.scalar (Fin n) η + (-1 : ℝ) • J.val.matrix).PosDef := by
    apply J.val.affine_posDef η (-1)
    intro x hx
    rw [closedFiber_spectrum hβ J] at hx
    obtain ⟨k, rfl⟩ := hx
    linarith [(articleNodes_interval hβ k).2]
  let e : Fin i → Fin n := fun k => ⟨0 + k.val, by omega⟩
  have he : Function.Injective e := by
    intro k l hkl
    apply Fin.ext
    have h := congrArg Fin.val hkl
    simpa [e] using h
  have hB := hA.submatrix he
  have hsub : (Matrix.scalar (Fin n) η + (-1 : ℝ) • J.val.matrix).submatrix e e =
      Matrix.scalar (Fin i) η - J.val.data.matrix 0 i := by
    rw [← J.val.data.matrix_principal_block n 0 i (by omega)]
    ext k l
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul, Chains.Jacobi.matrix]
    by_cases hkl : k = l
    · subst hkl; simp [e, sub_eq_add_neg]
    · have hkl' : (k : ℕ) ≠ l := fun h => hkl (Fin.ext h)
      simp [hkl, hkl', e]
  rw [hsub] at hB
  have hdet := hB.det_pos
  rw [← Matrix.eval_charpoly, ← JacobiData.block_eq_charpoly _ J.val.coupling_nonneg] at hdet
  rw [chainTransfer_constant]
  simpa [JacobiData.leading] using hdet

/-- The exact error recurrence: dividing the matrix recurrence by its scalar value at `η`
gives the error iteration of the momentum method, as long as the scalar values do not vanish. -/
theorem momentum_error_relation {d : Type*} [Fintype d] [DecidableEq d]
    (D : JacobiData) (η s : ℝ) (H : Matrix d d ℝ) (x₀ xs : d → ℝ) (x : ℕ → d → ℝ)
    (n : ℕ) (hq : ∀ i ≤ n, chainTransfer D (fun _ => η) i ≠ 0)
    (h₀ : x 0 = x₀)
    (h₁ : x 1 = x 0 - (s * chainTransfer D (fun _ => η) 0 / chainTransfer D (fun _ => η) 1) •
      (H *ᵥ (x 0 - xs)))
    (h₂ : ∀ i, x (i + 2) = x (i + 1) -
      (s * chainTransfer D (fun _ => η) (i + 1) / chainTransfer D (fun _ => η) (i + 2)) •
        (H *ᵥ (x (i + 1) - xs)) +
      (D.aSq (i + 1) * chainTransfer D (fun _ => η) i / chainTransfer D (fun _ => η) (i + 2)) •
        (x (i + 1) - x i)) :
    ∀ i ≤ n, x i - xs = ((chainTransfer D (fun _ => η) i)⁻¹ •
      chainTransfer D (fun _ => (η • 1 - s • H : Matrix d d ℝ)) i) *ᵥ (x₀ - xs) := by
  set q := chainTransfer D (fun _ => η) with hqdef
  set P := chainTransfer D (fun _ => (η • 1 - s • H : Matrix d d ℝ)) with hPdef
  have hP0 : P 0 = 1 := rfl
  have hP1 : P 1 = η • 1 - s • H - algebraMap ℝ (Matrix d d ℝ) (D.b 0) := rfl
  have hP2 (i : ℕ) : P (i + 2) =
      (η • 1 - s • H - algebraMap ℝ (Matrix d d ℝ) (D.b (i + 1))) * P (i + 1) -
        algebraMap ℝ (Matrix d d ℝ) (D.aSq (i + 1)) * P i := rfl
  have hq0 : q 0 = 1 := rfl
  have hq1 : q 1 = η - D.b 0 := rfl
  have hq2 (i : ℕ) : q (i + 2) = (η - D.b (i + 1)) * q (i + 1) - D.aSq (i + 1) * q i := rfl
  have halg (c : ℝ) : algebraMap ℝ (Matrix d d ℝ) c = c • (1 : Matrix d d ℝ) :=
    Algebra.algebraMap_eq_smul_one c
  intro i hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, hi, ih with
    | 0, _, _ =>
      rw [h₀, hP0, hq0, inv_one, one_smul, Matrix.one_mulVec]
    | 1, hi, _ =>
      have hp1 : q 1 ≠ 0 := hq 1 hi
      rw [h₁, h₀, hP1, hq0, halg]
      rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hb : η - D.b 0 = q 1 := hq1.symm
      ext k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination (-(x₀ k - xs k)) * hb
    | i + 2, hi, ih =>
      have hp2 : q (i + 2) ≠ 0 := hq (i + 2) hi
      have hp1 : q (i + 1) ≠ 0 := hq (i + 1) (by omega)
      have hp0 : q i ≠ 0 := hq i (by omega)
      have e1 := ih (i + 1) (by omega) (by omega)
      have e0 := ih i (by omega) (by omega)
      set v := x₀ - xs
      have hx2 := h₂ i
      have hdiff : x (i + 2) - xs = (x (i + 1) - xs) -
          (s * q (i + 1) / q (i + 2)) • (H *ᵥ (x (i + 1) - xs)) +
          (D.aSq (i + 1) * q i / q (i + 2)) • ((x (i + 1) - xs) - (x i - xs)) := by
        rw [hx2, sub_sub_sub_cancel_right]
        abel
      rw [hdiff, e1, e0, hP2, halg, halg]
      have hrec : (η - D.b (i + 1)) * q (i + 1) = q (i + 2) + D.aSq (i + 1) * q i := by
        rw [hq2]; ring
      ext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec,
        Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.one_mulVec]
      field_simp
      linear_combination (-(P (i + 1) *ᵥ v) k) * hrec

/-- The recurrence (1.5) as a gradient method with momentum. The affine map `λ ↦ η - sλ` sends
the spectral interval `[μ, L]` onto `[-1, 1]` with `μ ↦ 1`. With `π_i = Π_i(η)` the scalar
recurrence, the step sizes `α_i = sπ_i/π_{i+1}` and momentum coefficients
`γ_i = a_i^2 π_{i-1}/π_{i+1}` (`γ_0 = 0`), the errors of the iteration
`x_{i+1} = x_i - α_i H(x_i - x⋆) + γ_i (x_i - x_{i-1})` are `π_i^{-1} Π_i(X)(x_0 - x⋆)`. -/
theorem momentum_iteration {β : ℝ} (hβ : -1 < β) {n : ℕ} (J : closedFiber β hβ n)
    {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L)
    {d : Type*} [Fintype d] [DecidableEq d] (H : Matrix d d ℝ) (x₀ xs : d → ℝ) :
    let η := (L + μ) / (L - μ)
    let s := 2 / (L - μ)
    let X : Matrix d d ℝ := η • 1 - s • H
    let p (i : ℕ) : ℝ := chainTransfer J.val.data (fun _ => η) i
    let α (i : ℕ) : ℝ := s * p i / p (i + 1)
    let γ (i : ℕ) : ℝ := J.val.data.aSq i * p (i - 1) / p (i + 1)
    η - s * μ = 1 ∧ η - s * L = -1 ∧
    (∀ i ≤ n, 0 < p i) ∧ (∀ i < n, 0 < α i) ∧ (∀ i < n, 0 ≤ γ i) ∧
    ∀ x : ℕ → d → ℝ, x 0 = x₀ →
      (∀ i, x (i + 1) = x i - α i • (H *ᵥ (x i - xs)) + γ i • (x i - x (i - 1))) →
      ∀ i ≤ n, x i - xs = ((p i)⁻¹ • chainTransfer J.val.data (fun _ => X) i) *ᵥ (x₀ - xs) := by
  intro η s X p α γ
  have hLμ : 0 < L - μ := sub_pos.mpr hμL
  have hη : 1 ≤ η := by
    change 1 ≤ (L + μ) / (L - μ)
    rw [one_le_div hLμ]
    linarith
  have hs : 0 < s := div_pos two_pos hLμ
  have hp : ∀ i ≤ n, 0 < p i := fun i hi => closedFiber_leading_value_pos hβ J hη hi
  refine ⟨?_, ?_, hp, ?_, ?_, ?_⟩
  · change (L + μ) / (L - μ) - 2 / (L - μ) * μ = 1
    field_simp
    ring
  · change (L + μ) / (L - μ) - 2 / (L - μ) * L = -1
    field_simp
    ring
  · intro i hi
    exact div_pos (mul_pos hs (hp i hi.le)) (hp (i + 1) hi)
  · intro i hi
    exact div_nonneg (mul_nonneg (J.val.coupling_nonneg i) (hp (i - 1) (by omega)).le)
      (hp (i + 1) hi).le
  · intro x h0 hx
    apply momentum_error_relation J.val.data η s H x₀ xs x n (fun i hi => (hp i hi).ne') h0
    · rw [hx 0]
      simp only [sub_self, smul_zero, add_zero, α]
      rfl
    · intro i
      rw [hx (i + 1)]
      simp only [α, γ, Nat.add_sub_cancel]
      rfl

end
end PersymmetricExtremals
