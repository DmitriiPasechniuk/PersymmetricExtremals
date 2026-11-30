import PersymmetricExtremals.Basic
import PersymmetricExtremals.Finite.CosineSpectrum

namespace PersymmetricExtremals.Finite.CosineModel

noncomputable section
open Chains Matrix
open scoped BigOperators
variable {n : ℕ} {γ d : ℝ}

/-- The paper's Perron vector of the concrete cosine chain, normalized at row zero. -/
def ground (n : ℕ) (γ d : ℝ) (hγ : 0 < γ) (hd : 0 < d) : Fin (n+1) → ℝ :=
  groundState (model n γ d hγ hd) (model_irreducible hγ hd)

theorem difference_ground (hγ : 0 < γ) (hd : 0 < d) :
    difference n γ d *ᵥ ground n γ d hγ hd = 0 := by
  let D := difference n γ d
  let u := ground n γ d hγ hd
  have hg : (Dᵀ * D) *ᵥ u = 0 := by
    change ((difference n γ d)ᵀ * difference n γ d) *ᵥ u = 0
    rw [transpose_mul hγ hd, sub_mulVec]
    have hu : (model n γ d hγ hd).matrix *ᵥ u = (topNode n γ d) • u := by
      rw [← model_topEigenvalue hγ hd]
      exact groundState_mulVec _ _
    simp [hu]
  have hz : (D *ᵥ u) ⬝ᵥ (D *ᵥ u) = 0 := by
    have hz := congrArg (fun w => u ⬝ᵥ w) hg
    rwa [← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_zero] at hz
  funext i
  have hle := Finset.single_le_sum
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => mul_self_nonneg ((D *ᵥ u) j))
    (Finset.mem_univ i)
  change (D *ᵥ u) i * (D *ᵥ u) i ≤ (D *ᵥ u) ⬝ᵥ (D *ᵥ u) at hle
  rw [hz] at hle
  exact (mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _)))

theorem ground_balance (hγ : 0 < γ) (hd : 0 < d) (m : Fin n) :
    left n γ d m * ground n γ d hγ hd m.castSucc =
      right n γ d m * ground n γ d hγ hd m.succ := by
  have he := congrFun (difference_ground hγ hd) m
  rw [difference_mulVec, Pi.zero_apply] at he
  exact sub_eq_zero.mp he

/-- The first equality of (A.5) derived from the Perron vector. -/
theorem ground_ratio (hγ : 0 < γ) (hd : 0 < d) (m : Fin n) :
    (ground n γ d hγ hd m.succ)^2 / (ground n γ d hγ hd m.castSucc)^2 =
      B n γ d m / C n γ d (m+1) := by
  have hu := groundState_pos (model n γ d hγ hd) (model_irreducible hγ hd) m.castSucc
  have hc := C_pos hγ hd (m := m.val+1) (by omega) m.isLt
  apply (div_eq_div_iff (pow_ne_zero _ hu.ne') hc.ne').2
  have he := congrArg (fun t : ℝ => t^2) (ground_balance hγ hd m)
  rw [mul_pow, mul_pow, pow_two (left n γ d m), pow_two (right n γ d m),
    left_sq hγ hd m.isLt, right_sq hγ hd m.isLt] at he
  change (ground n γ d hγ hd m.succ)^2 * C n γ d (m+1) =
    B n γ d m * (ground n γ d hγ hd m.castSucc)^2
  linear_combination -2 * he

private theorem sine_ratio_arithmetic {a b p q r s t : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    (a*b/(p*q))/(s*t/(q*r)) = (r/p)*(a*b/(s*t)) := by
  field_simp [hp,hq,hr,hs,ht]

theorem coefficient_ratio (hγ : 0 < γ) (hd : 0 < d) (m : Fin n) :
    let S := sine n γ d
    let v := center γ d
    B n γ d m / C n γ d (m+1) =
      (S (m+v+1) / S (m+v)) * (S (m+γ+1/2) * S (m+2*v) / (S (m+1) * S (m+d+1/2))) := by
  have hm : (m.val : ℝ) + 1 ≤ n := by exact_mod_cast (show m.val+1 ≤ n from m.isLt)
  have h₀ : (0:ℝ) ≤ m.val := by positivity
  let S := sine n γ d
  let v := center γ d
  have hs (r : ℝ) (h₁ : 0 < r) (h₂ : r < size n γ d) : S r ≠ 0 :=
    (sine_pos hγ hd h₁ h₂).ne'
  have h₁ : S (m+v) ≠ 0 := by
    apply hs <;> dsimp [v,center,size] <;> linarith
  have h₂ : S (m+v+1/2) ≠ 0 := by
    apply hs <;> dsimp [v,center,size] <;> linarith
  have h₃ : S (m+v+1) ≠ 0 := by
    apply hs <;> dsimp [v,center,size] <;> linarith
  have h₄ : S (m+1) ≠ 0 := by
    apply hs <;> (try unfold size) <;> linarith
  have h₅ : S (m+d+1/2) ≠ 0 := by
    apply hs <;> (try unfold size) <;> linarith
  dsimp only
  unfold B C
  dsimp only
  push_cast
  change (S (m+γ+1/2)*S (m+2*v)/(S (m+v)*S (m+v+1/2))) /
    (S (m+1)*S (m+1+d-1/2)/(S (m+1+v-1/2)*S (m+1+v))) =
      S (m+v+1) / S (m+v) * (S (m+γ+1/2)*S (m+2*v)/(S (m+1)*S (m+d+1/2)))
  rw [show (m:ℝ)+1+d-1/2=m+d+1/2 by ring,
    show (m:ℝ)+1+v-1/2=m+v+1/2 by ring, show (m:ℝ)+1+v=m+v+1 by ring]
  exact sine_ratio_arithmetic h₁ h₂ h₃ h₄ h₅

theorem conductance_eq (hγ : 0 < γ) (hd : 0 < d) (m : Fin n) :
    edgeConductance (model n γ d hγ hd) (ground n γ d hγ hd) m =
      B n γ d m * (ground n γ d hγ hd m.castSucc)^2 / 2 := by
  unfold edgeConductance
  rw [model_upper hγ hd, ← left_mul_right hγ hd m.isLt]
  let u := ground n γ d hγ hd
  calc
    (left n γ d m * right n γ d m) * u m.castSucc * u m.succ =
        (left n γ d m * u m.castSucc) * (right n γ d m * u m.succ) := by ring
    _ = (left n γ d m * left n γ d m) * (u m.castSucc)^2 := by
      rw [← ground_balance hγ hd m]
      ring
    _ = _ := by rw [left_sq hγ hd m.isLt]; ring

/-- The parameter `d_β` in the printed half-left-parameter cosine model. -/
def betaRight (β : ℝ) : ℝ := β/2 + 3/4

theorem betaRight_pos {β : ℝ} (hβ : -1 < β) : 0 < betaRight β := by
  unfold betaRight
  linarith

theorem beta_size (β : ℝ) : size n (1/2) (betaRight β) = shiftedSize β (n+1) := by
  unfold size shiftedSize betaRight
  push_cast
  ring

abbrev betaModel {β : ℝ} (hβ : -1 < β) (n : ℕ) : Jacobi (n+1) :=
  model n (1/2) (betaRight β) (by norm_num) (betaRight_pos hβ)

abbrev betaGround {β : ℝ} (hβ : -1 < β) (n : ℕ) : Fin (n+1) → ℝ :=
  ground n (1/2) (betaRight β) (by norm_num) (betaRight_pos hβ)

theorem half_ratio {d : ℝ} (hd : 0 < d) (m : Fin n) :
    B n (1/2) d m / C n (1/2) d (m+1) =
      sine n (1/2) d (m+center (1/2) d+1) / sine n (1/2) d (m+center (1/2) d) := by
  have hh : (0:ℝ) < 1/2 := by norm_num
  have hm : (m.val:ℝ)+1 ≤ n := by exact_mod_cast (show m.val+1 ≤ n from m.isLt)
  have hm₀ : (0:ℝ) ≤ m.val := by positivity
  have h₁ : 0 < sine n (1/2) d (m+1) := by
    apply sine_pos hh hd <;> (try unfold size) <;> linarith
  have h₂ : 0 < sine n (1/2) d (m+d+1/2) := by
    apply sine_pos hh hd <;> (try unfold size) <;> linarith
  rw [coefficient_ratio hh hd m]
  rw [show (m:ℝ)+1/2+1/2 = m+1 by ring,
    show (m:ℝ)+2*center (1/2) d = m+d+1/2 by unfold center; ring,
    div_self (mul_pos h₁ h₂).ne', mul_one]

/-- The normalized Perron weights in Lemma A.3. -/
theorem half_ground_square {d : ℝ} (hd : 0 < d) (m : Fin (n+1)) :
    (ground n (1/2) d (by norm_num) hd m)^2 =
      sine n (1/2) d (m+center (1/2) d) / sine n (1/2) d (center (1/2) d) := by
  let S := sine n (1/2) d
  let v := center (1/2) d
  let g := ground n (1/2) d (by norm_num) hd
  have hh : (0:ℝ) < 1/2 := by norm_num
  have hs (k : ℕ) (hk : k ≤ n) : 0 < S (k+v) := by
    have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
    apply sine_pos hh hd <;> dsimp [v,center,size] <;> linarith
  have hg (k : ℕ) (hk : k < n+1) : (g ⟨k, hk⟩)^2 = S (k+v) / S v := by
    induction k with
    | zero =>
      have hz : g 0 = 1 := groundState_first _ _
      simp [hz, div_self (show S v ≠ 0 by simpa using (hs 0 (by omega)).ne')]
    | succ k ih =>
      let j : Fin n := ⟨k, by omega⟩
      have hz := ground_ratio (n := n) hh hd j
      rw [half_ratio hd j] at hz
      change (g ⟨k+1, hk⟩)^2 / (g ⟨k, by omega⟩)^2 = S (k+v+1) / S (k+v) at hz
      rw [ih (by omega)] at hz
      have hne : S (k+v) ≠ 0 := (hs k (by omega)).ne'
      have hv : S v ≠ 0 := by simpa using (hs 0 (by omega)).ne'
      have hq := (div_eq_div_iff (div_ne_zero hne hv) hne).mp hz
      rw [← mul_div_assoc, mul_comm (S (k+v+1)), mul_div_assoc] at hq
      apply (mul_left_cancel₀ hne)
      rw [mul_comm (S (k+v)), hq]
      push_cast
      ring_nf
  exact hg m.val m.isLt

/-- The conductance identity in Lemma A.3. -/
theorem half_conductance {d : ℝ} (hd : 0 < d) (m : Fin n) :
    let S := sine n (1/2) d
    let v := center (1/2) d
    edgeConductance (model n (1/2) d (by norm_num) hd)
      (ground n (1/2) d (by norm_num) hd) m =
      S (m+1)*S (m+2*v)/(2*S v*S (m+v+1/2)) := by
  let S := sine n (1/2) d
  let v := center (1/2) d
  have hh : (0:ℝ) < 1/2 := by norm_num
  have hm : (m.val:ℝ)+1 ≤ n := by exact_mod_cast (show m.val+1 ≤ n from m.isLt)
  have hm₀ : (0:ℝ) ≤ m.val := by positivity
  have hs (r : ℝ) (hr : 0 < r) (hr' : r < size n (1/2) d) : S r ≠ 0 :=
    (sine_pos hh hd hr hr').ne'
  have hv : S v ≠ 0 := by apply hs <;> dsimp [v,center,size] <;> linarith
  have h₁ : S (m+v) ≠ 0 := by apply hs <;> dsimp [v,center,size] <;> linarith
  have h₂ : S (m+v+1/2) ≠ 0 := by apply hs <;> dsimp [v,center,size] <;> linarith
  rw [conductance_eq hh hd, half_ground_square hd]
  unfold B
  change (S (m+1/2+1/2)*S (m+2*v)/(S (m+v)*S (m+v+1/2))) *
    (S (m+v)/S v)/2 = S (m+1)*S (m+2*v)/(2*S v*S (m+v+1/2))
  rw [show (m:ℝ)+1/2+1/2=m+1 by ring]
  field_simp [hv,h₁,h₂]

theorem half_conductance_sine_difference {d : ℝ} (hd : 0 < d) (m : Fin n) :
    let h := step n (1/2) d
    let v := center (1/2) d
    let s := (m+v+1/2)*h
    let τ := v-1/2
    edgeConductance (model n (1/2) d (by norm_num) hd)
      (ground n (1/2) d (by norm_num) hd) m =
      (Real.sin s^2 - Real.sin (τ*h)^2)/(2*Real.sin (v*h)*Real.sin s) := by
  rw [half_conductance hd m]
  dsimp only
  unfold sine
  let h := step n (1/2) d
  let v := center (1/2) d
  let s := (m+v+1/2)*h
  let τ := (v-1/2)*h
  rw [show (m+1)*h = s-τ by dsimp [s,τ]; ring,
    show (m+2*v)*h = s+τ by dsimp [s,τ]; ring]
  congr 1
  rw [Real.sin_sub, Real.sin_add]
  nlinarith only [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq τ,
    congrArg (fun x => Real.sin τ ^ 2 * x) (Real.sin_sq_add_cos_sq s),
    congrArg (fun x => Real.sin s ^ 2 * x) (Real.sin_sq_add_cos_sq τ)]

end
end PersymmetricExtremals.Finite.CosineModel
