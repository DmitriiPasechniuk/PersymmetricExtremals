import PersymmetricExtremals.Jacobi.Classical
import Mathlib.Analysis.Real.Pi.Wallis

namespace PersymmetricExtremals.Jacobi

open Polynomial Real
noncomputable section

private theorem half_endpoint_succ (n : ℕ) :
    endpointBinomial (-1/2) (n+1)=
      endpointBinomial (-1/2) n*((2*(n:ℝ)+1)/(2*(n:ℝ)+2)) := by
  unfold endpointBinomial
  rw [ascPochhammer_succ_right,eval_mul,eval_add,eval_X,eval_natCast,Nat.factorial_succ]
  push_cast
  have hN : (0:ℝ)<(n:ℝ)+1 := by positivity
  have hf : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hD : (0:ℝ)<2*(n:ℝ)+2 := by positivity
  field_simp [hN.ne',hf,hD.ne']
  ring

theorem half_endpoint_wallis (n : ℕ) :
    Wallis.W n*(2*(n:ℝ)+1)*(endpointBinomial (-1/2) n)^2=1 := by
  induction n with
  | zero => simp [Wallis.W,endpointBinomial]
  | succ n ih =>
    rw [Wallis.W_succ,half_endpoint_succ,Nat.cast_succ]
    have h₁ : 0<2*(n:ℝ)+1 := by positivity
    have h₂ : 0<2*(n:ℝ)+2 := by positivity
    have h₃ : 0<2*(n:ℝ)+3 := by positivity
    calc
      _ = Wallis.W n*(2*(n:ℝ)+1)*(endpointBinomial (-1/2) n)^2 := by
        field_simp [h₁.ne',h₂.ne',h₃.ne']
        ring
      _ = _ := ih

theorem half_endpoint_square_bounds (n : ℕ) :
    (2/π)/(2*(n:ℝ)+1)≤(endpointBinomial (-1/2) n)^2 ∧
    (endpointBinomial (-1/2) n)^2≤(4/π)/(2*(n:ℝ)+1) := by
  let b := endpointBinomial (-1/2) n
  let d := 2*(n:ℝ)+1
  have hd : 0<d := by dsimp [d]; positivity
  have hWallis : Wallis.W n*d*b^2=1 := half_endpoint_wallis n
  have hWallis' : Wallis.W n*b^2=1/d := by
    apply (eq_div_iff hd.ne').mpr
    calc
      _ = Wallis.W n*d*b^2 := by ring
      _ = 1 := hWallis
  have hl : π/4≤Wallis.W n := by
    have hFrac : (1/2:ℝ)≤(2*(n:ℝ)+1)/(2*(n:ℝ)+2) := by
      apply (le_div_iff₀ (by positivity : 0<2*(n:ℝ)+2)).mpr
      linarith only [Nat.cast_nonneg (α:=ℝ) n]
    calc
      _ = (1/2)*(π/2) := by ring
      _ ≤ ((2*(n:ℝ)+1)/(2*(n:ℝ)+2))*(π/2) :=
        mul_le_mul_of_nonneg_right hFrac (by positivity)
      _ ≤ _ := Wallis.le_W n
  have h₁ := mul_le_mul_of_nonneg_right (Wallis.W_le n) (sq_nonneg b)
  have h₂ := mul_le_mul_of_nonneg_right hl (sq_nonneg b)
  rw [hWallis'] at h₁ h₂
  constructor
  · change (2/π)/d≤b^2
    calc
      _ = (1/d)/(π/2) := by simp only [div_eq_mul_inv]; ring
      _ ≤ _ := (div_le_iff₀ (show 0<π/2 by positivity)).mpr (by simpa only [mul_comm] using h₁)
  · change b^2≤(4/π)/d
    calc
      _ ≤ (1/d)/(π/4) := (le_div_iff₀ (by positivity : 0<π/4)).mpr
        (by simpa only [mul_comm] using h₂)
      _ = _ := by simp only [div_eq_mul_inv]; ring

end
end PersymmetricExtremals.Jacobi
