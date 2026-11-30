import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineWeightRatio
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Log-convexity of the two consecutive Legendre weights. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set

private theorem log_expSum_convexOn {ι : Type*} {w : ℝ → ℝ} {a b : ι → ℝ}
    (hPos : ∀ s ∈ Ioi 0, 0 < w s)
    (hSum : ∀ s ∈ Ioi 0, HasSum (fun j => exp (a j+b j*s)) (w s)) :
    ConvexOn ℝ (Ioi 0) (fun s => log (w s)) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy α β hα hβ hαβ
  let z := α*x+β*y
  let K := α*log (w x)+β*log (w y)
  have hz : z ∈ Ioi 0 := (convex_Ioi (0:ℝ)) hx hy hα hβ hαβ
  change log (w z) ≤ K
  rw [← log_exp K]
  apply (log_le_log_iff (hPos z hz) (exp_pos K)).2
  have hsZ := (hSum z hz).mul_left (exp (-K))
  have hsX := (hSum x hx).mul_left (α*(w x)⁻¹)
  have hsY := (hSum y hy).mul_left (β*(w y)⁻¹)
  have hCompare (j : ι) : exp (-K)*exp (a j+b j*z) ≤
      (α*(w x)⁻¹)*exp (a j+b j*x)+(β*(w y)⁻¹)*exp (a j+b j*y) := by
    have hEq : -K+(a j+b j*z) =
        α*(a j+b j*x-log (w x))+β*(a j+b j*y-log (w y)) := by
      dsimp [K,z]
      linear_combination -(a j)*hαβ
    rw [← exp_add,hEq]
    have h := convexOn_exp.2 (mem_univ (a j+b j*x-log (w x)))
      (mem_univ (a j+b j*y-log (w y))) hα hβ hαβ
    simp only [smul_eq_mul] at h
    convert h using 1
    simp only [exp_sub,exp_log (hPos x hx),exp_log (hPos y hy),div_eq_mul_inv]
    ring
  have h := hsZ.summable.tsum_le_tsum hCompare (hsX.add hsY).summable
  rw [hsZ.tsum_eq,(hsX.add hsY).tsum_eq] at h
  have hX : (α*(w x)⁻¹)*w x = α := by rw [mul_assoc,inv_mul_cancel₀ (hPos x hx).ne',mul_one]
  have hY : (β*(w y)⁻¹)*w y = β := by rw [mul_assoc,inv_mul_cancel₀ (hPos y hy).ne',mul_one]
  rw [hX,hY,hαβ,exp_neg,inv_mul_eq_div] at h
  exact (div_le_one (exp_pos K)).1 h

theorem legendreHeineSumWeight_log_formula (n : ℕ) {s : ℝ} (hs : 0 < s) :
    log (legendreHeineSumWeight n s) = -((n:ℝ)+1)*s + log (2*cosh (s/2)) := by
  rw [legendreHeineSumWeight_eq_cosh n hs,log_mul (exp_pos _).ne' (mul_pos two_pos (cosh_pos _)).ne',log_exp]

theorem legendreHeineSumWeight_log_convexOn (n : ℕ) :
    ConvexOn ℝ (Ioi 0) (fun s => log (legendreHeineSumWeight n s)) := by
  apply log_expSum_convexOn (ι := Fin 2) (a := fun _ => 0) (b := fun j => -((n:ℝ)+j.val+1/2))
  · exact fun s hs => legendreHeineSumWeight_pos n hs
  · intro s hs
    convert hasSum_fintype (fun j : Fin 2 => exp (0+(-((n:ℝ)+j.val+1/2))*s)) using 1
    rw [Fin.sum_univ_two,legendreHeineSumWeight_eq_exps n hs]
    push_cast
    norm_num

theorem legendreHeineDerivativeWeight_log_convexOn (n : ℕ) :
    ConvexOn ℝ (Ioi 0) (fun s => log (legendreHeineDerivativeWeight n s)) := by
  apply log_expSum_convexOn (ι := ℕ) (a := fun j => log (2*((n:ℝ)+j+3/2)))
    (b := fun j => -((n:ℝ)+j+3/2))
  · exact fun s hs => legendreHeineDerivativeWeight_pos n hs
  · intro s hs
    convert legendreHeineDerivativeWeight_hasSum n hs using 1
    funext j
    rw [exp_add,exp_log (show 0 < 2*((n:ℝ)+j+3/2) by positivity)]

end

end PersymmetricExtremals.Chains.SineContinuum
