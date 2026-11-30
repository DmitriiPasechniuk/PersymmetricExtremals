import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace PersymmetricExtremals.Finite.CosineModel

open Real
noncomputable section

private theorem cosine_inverse_square_telescope {x : ℝ} (hx : 0<x) :
    1/(x+1)^2≤1/x-1/(x+1) := by
  have hx' : 0<x+1 := by positivity
  calc
    _ ≤ 1/(x*(x+1)) := div_le_div_of_nonneg_left zero_le_one (mul_pos hx hx') (by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx'.le)
    _ = _ := by field_simp [hx.ne',hx'.ne']; ring

/-- Iteration of the large-angle amplitude estimate with its telescoping sum. -/
theorem cosine_oscillation_growth (α : ℕ → ℝ) (hα : ∀ j, 0≤α j)
    {s m : ℕ} (hm : s≤m) {T D : ℝ} (hT : 0≤T) (hD : 0≤D)
    (hStep : ∀ j, s<j → j≤m →
      α j≤(exp T+D/((j:ℝ)+1)^2)*α (j-1)) :
    α m≤exp (((m:ℝ)-(s:ℝ))*T+D/((s:ℝ)+1))*α s := by
  have hGrowth (k : ℕ) (hk : s+k≤m) :
      α (s+k)≤exp ((k:ℝ)*T+D*(1/((s:ℝ)+1)-1/((s:ℝ)+(k:ℝ)+1)))*α s := by
    induction k with
    | zero => simpa only [Nat.cast_zero,zero_mul,add_zero,sub_self,mul_zero,exp_zero,one_mul] using (le_rfl : α s≤α s)
    | succ k ih =>
      let q := (s:ℝ)+(k:ℝ)+1
      let v := (k:ℝ)*T+D*(1/((s:ℝ)+1)-1/q)
      let w := D/(q+1)^2
      have hq : 0<q := by dsimp only [q]; positivity
      have hw : 0≤w := by dsimp only [w]; positivity
      have hk' : s+k≤m := by omega
      have hprev : α (s+k)≤exp v*α s := ih hk'
      have hthis := hStep (s+(k+1)) (by omega) hk
      have hIndex : s+(k+1)-1=s+k := by omega
      have hCast : ((s+(k+1):ℕ):ℝ)+1=q+1 := by dsimp only [q]; push_cast; ring
      rw [hIndex,hCast] at hthis
      have hstep : exp T+w≤exp (T+w) := by
        calc
          _ ≤ exp T+exp T*w := add_le_add le_rfl (le_mul_of_one_le_left hw (one_le_exp hT))
          _ = exp T*(w+1) := by ring
          _ ≤ exp T*exp w := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
          _ = _ := by rw [exp_add]
      have hsquare : w≤D*(1/q-1/(q+1)) := by
        dsimp only [w]
        rw [show D/(q+1)^2=D*(1/(q+1)^2) by ring]
        exact mul_le_mul_of_nonneg_left (cosine_inverse_square_telescope hq) hD
      change α (s+(k+1))≤exp (((k+1:ℕ):ℝ)*T+D*(1/((s:ℝ)+1)-1/((s:ℝ)+((k+1:ℕ):ℝ)+1)))*α s
      rw [Nat.cast_succ]
      have he : (s:ℝ)+((k:ℝ)+1)+1=q+1 := by dsimp only [q]; ring
      rw [he]
      calc
        _ ≤ (exp T+w)*α (s+k) := hthis
        _ ≤ exp (T+w)*(exp v*α s) := mul_le_mul hstep hprev (hα _) (exp_pos _).le
        _ = exp (T+w+v)*α s := by simp only [exp_add]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (hα _)
          apply exp_le_exp.mpr
          dsimp only [v]
          simp only [mul_sub] at hsquare ⊢
          nlinarith only [hsquare]
  let k := m-s
  have hk : s+k=m := by dsimp only [k]; omega
  have he : (k:ℝ)=(m:ℝ)-(s:ℝ) := by dsimp only [k]; exact Nat.cast_sub hm
  have H := hGrowth k hk.le
  rw [hk,he] at H
  refine H.trans ?_
  apply mul_le_mul_of_nonneg_right _ (hα _)
  apply exp_le_exp.mpr
  have hg : 0≤1/((s:ℝ)+((m:ℝ)-(s:ℝ))+1) := by
    rw [show (s:ℝ)+((m:ℝ)-(s:ℝ))+1=(m:ℝ)+1 by ring]
    positivity
  have h := mul_le_mul_of_nonneg_left (sub_le_self (1/((s:ℝ)+1)) hg) hD
  exact add_le_add le_rfl (h.trans_eq (by ring))

end
end PersymmetricExtremals.Finite.CosineModel
