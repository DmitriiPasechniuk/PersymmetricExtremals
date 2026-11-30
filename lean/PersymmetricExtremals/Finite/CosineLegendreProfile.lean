import PersymmetricExtremals.Finite.CosineLegendreFlow
import PersymmetricExtremals.Finite.CosineAffine
import PersymmetricExtremals.Chains.SineContinuum.LegendreGreenLogBounds

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
open Chains.SineContinuum Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

def legendreProfile (β : ℝ) (n : ℕ) (i : Fin (n+1)) : ℝ :=
  sineDensity (legendreNode β n i / π)

theorem legendreNode_rev (hβ : -1 < β) (i : Fin (n+1)) :
    legendreNode β n i.rev = π - legendreNode β n i := by
  unfold legendreNode
  rw [Fin.val_rev]
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  rw [show n+1-(i.val+1) = n-i.val by omega, Nat.cast_sub hi, ← legendreStep_mul hβ n]
  ring

theorem legendreProfile_eq (hβ : -1 < β) (i : Fin (n+1)) :
    legendreProfile β n i =
      (2/π)*sin (legendreNode β n i)*legendreSample β n i i := by
  unfold legendreProfile legendreSample
  have hi := legendreNode_mem hβ i
  have h := profile_eq_kernel (t := legendreNode β n i / π)
    ⟨div_pos hi.1 pi_pos, (div_lt_one pi_pos).mpr hi.2⟩
  rw [show π*(legendreNode β n i/π) = legendreNode β n i by field_simp [pi_ne_zero]] at h
  exact h

theorem legendreSample_diagonal_rev (hβ : -1 < β) (i : Fin (n+1)) :
    legendreSample β n i.rev i.rev = legendreSample β n i i := by
  unfold legendreSample
  rw [legendreNode_rev hβ, kernel_diagonal, kernel_diagonal]
  unfold rightMode
  rw [show π-(π-legendreNode β n i) = legendreNode β n i by ring]
  ring

theorem legendreProfile_rev (hβ : -1 < β) (i : Fin (n+1)) :
    legendreProfile β n i.rev = legendreProfile β n i := by
  rw [legendreProfile_eq hβ, legendreProfile_eq hβ, legendreSample_diagonal_rev hβ,
    legendreNode_rev hβ, sin_pi_sub]

theorem betaGround_sq_prefactor (hβ : -1 < β) (i : Fin (n+1)) :
    (betaGround hβ n i)^2 *
        (2*sin (legendreShift β*legendreStep β n)/legendreStep β n) *
        legendreSample β n i i =
      shiftedSize β (n+1) * legendreProfile β n i := by
  let v := legendreShift β
  let h := legendreStep β n
  have h₀ : 0 < h := legendreStep_pos hβ n
  have hi := legendreNode_mem hβ (0 : Fin (n+1))
  have hs₀ : 0 < sin (v*h) := by
    change (0:ℝ) < legendreNode β n (0 : Fin (n+1)) ∧ _ at hi
    have hs := sin_pos_of_pos_of_lt_pi hi.1 hi.2
    simpa [legendreNode, v, h] using hs
  have hsq : (betaGround hβ n i)^2 = sin (legendreNode β n i)/sin (v*h) :=
    half_ground_square (betaRight_pos hβ) i
  rw [hsq, legendreProfile_eq hβ, ← beta_size]
  change _ = size n (1/2) (betaRight β) * ((2/π)*sin (legendreNode β n i)*_)
  rw [show size n (1/2) (betaRight β) = π/h by
    dsimp [h, legendreStep, step]
    field_simp [pi_ne_zero, (size_pos (n := n) (by norm_num : (0 : ℝ) < 1/2)
      (betaRight_pos hβ)).ne']]
  let S := sin (legendreNode β n i)
  let Γ := legendreSample β n i i
  change (S/sin (v*h))*(2*sin (v*h)/h)*Γ = (π/h)*((2/π)*S*Γ)
  field_simp [h₀.ne', hs₀.ne', pi_ne_zero]

theorem betaModel_diagonal_reflection (hβ : -1 < β) (i : Fin (n+1)) :
    (betaModel hβ n).green i.rev i.rev = (betaModel hβ n).green i i :=
  green_diagonal_symmetric _ (model_persymmetric (by norm_num) (betaRight_pos hβ)) i

theorem shiftedModel_energy_eq (hβ : -1 < β) :
    (shiftedModel hβ n).energy =
      (1-epsilon β n)⁻¹ ^ 2 * (betaModel hβ n).energy := by
  unfold Chains.Jacobi.energy
  rw [shiftedModel_green hβ, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Matrix.smul_apply, smul_eq_mul, mul_pow]

theorem betaModel_diagonal_eq_rate_iff (hβ : -1 < β) (i : Fin (n+1)) (e : ℝ) :
    (betaModel hβ n).green i i = shiftedSize β (n+1)*legendreProfile β n i*(1+e) ↔
    (betaModel hβ n).green i i / (betaGround hβ n i)^2 =
      (2*sin (legendreShift β*legendreStep β n)/legendreStep β n)*
        legendreSample β n i i*(1+e) := by
  have hu : 0 < betaGround hβ n i :=
    groundState_pos _ (model_irreducible (by norm_num) (betaRight_pos hβ)) i
  rw [div_eq_iff (pow_ne_zero _ hu.ne'), ← betaGround_sq_prefactor hβ i]
  have he :
      (betaGround hβ n i)^2 *
        (2*sin (legendreShift β*legendreStep β n)/legendreStep β n) *
        legendreSample β n i i * (1+e) =
      (2*sin (legendreShift β*legendreStep β n)/legendreStep β n)*
        legendreSample β n i i*(1+e) * (betaGround hβ n i)^2 := by ring
  rw [he]

private theorem legendreLog_node_affine (hβ : -1 < β) :
    ∃ D ≥ (1:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      legendreLog (legendreNode β n i) ≤ D + log ((n:ℝ)+1) := by
  let v := legendreShift β
  let B := 2 + 1/v
  have hv : 0 < v := legendreShift_pos hβ
  have hB : 2 ≤ B := by
    dsimp [B]
    linarith only [div_nonneg (show 0 ≤ (1:ℝ) by norm_num) hv.le]
  have hB₀ : 0 < B := (by norm_num : (0:ℝ) < 2).trans_le hB
  have hlB := log_nonneg ((by norm_num : (1:ℝ) ≤ 2).trans hB)
  refine ⟨1+log B, by linarith, ?_⟩
  intro n i
  have h := legendreStep_pos hβ n
  have hN := legendreNode_mem hβ i
  have hv' : 0 < (i.val:ℝ)+v := by
    dsimp [v]
    positivity
  have he : π/(legendreNode β n i) = ((n:ℝ)+2*v)/((i.val:ℝ)+v) := by
    rw [← legendreStep_mul hβ n]
    unfold legendreNode
    change (((n:ℝ)+2*v)*legendreStep β n)/(((i.val:ℝ)+v)*legendreStep β n) = _
    field_simp [h.ne', hv'.ne']
  have hle : ((n:ℝ)+2*v)/((i.val:ℝ)+v) ≤ B*((n:ℝ)+1) := by
    calc
      _ ≤ ((n:ℝ)+2*v)/v := by
        gcongr
        exact le_add_of_nonneg_left (Nat.cast_nonneg i.val)
      _ = (n:ℝ)/v+2 := by rw [add_div,mul_div_assoc,div_self hv.ne',mul_one]
      _ ≤ _ := by
        dsimp [B]
        have hn₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
        ring_nf
        linarith only [hn₀,inv_nonneg.mpr hv.le]
  have hlog := log_le_log (div_pos pi_pos hN.1) (he ▸ hle)
  rw [log_mul hB₀.ne' (by positivity : (n:ℝ)+1 ≠ 0)] at hlog
  unfold legendreLog
  calc
    _ ≤ 1+log B+log ((n:ℝ)+1) := by linarith only [hlog]


theorem legendreLog_node_bound (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ i : Fin (n+1),
      legendreLog (legendreNode β n i) ≤ C * log ((n:ℝ)+1) := by
  obtain ⟨D,hD,h⟩ := legendreLog_node_affine hβ
  have hp : (0:ℝ) < log 2 := log_pos (by norm_num)
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  refine ⟨1 + D/log 2, by positivity, fun n hn i => (h n i).trans ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : log 2 ≤ log ((n:ℝ)+1) := log_le_log (by norm_num) (by linarith)
  have hd := mul_le_mul_of_nonneg_left hl (div_nonneg (by linarith : 0 ≤ D) hp.le)
  have he : (D/log 2)*log 2 = D := by field_simp [hp.ne']
  nlinarith only [hd,he]

/-- The estimate with the factor `1 + log` also covers the chain of size one. -/
theorem legendreLog_node_bound_one_add (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      legendreLog (legendreNode β n i) ≤ C * (1 + log ((n:ℝ)+1)) := by
  obtain ⟨D,hD,h⟩ := legendreLog_node_affine hβ
  refine ⟨D, by linarith, fun n i => (h n i).trans ?_⟩
  have hl : 0 ≤ log ((n:ℝ)+1) :=
    log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))
  nlinarith only [mul_nonneg (sub_nonneg.mpr hD) hl]

end
end PersymmetricExtremals.Finite.CosineModel
