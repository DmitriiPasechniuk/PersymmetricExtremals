import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory
open scoped Interval ContDiff
noncomputable section

private theorem linearization_remainder {f : ℝ → ℝ} {a b m x M : ℝ}
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 f x)
    (hM : ∀ x ∈ Icc a b, |iteratedDeriv 2 f x| ≤ M)
    (hm : m ∈ Icc a b) (hx : x ∈ Icc a b) :
    |f x-(f m+deriv f m*(x-m))| ≤ (M/2)*(x-m)^2 := by
  by_cases he : m = x
  · subst x
    simp
  have hsub := uIcc_subset_Icc hm hx
  have hC : ContDiffOn ℝ 2 f (uIcc m x) :=
    fun y hy => (hf y (hsub hy)).contDiffWithinAt
  obtain ⟨z,hz,hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) he hC
  have hder : derivWithin f (uIcc m x) m = deriv f m :=
    ((hf m hm).differentiableAt (by norm_num)).derivWithin ((uniqueDiffOn_uIcc he) m left_mem_uIcc)
  have hlin : taylorWithinEval f 1 (uIcc m x) m x = f m+deriv f m*(x-m) := by
    rw [show (1:ℕ)=0+1 from rfl,taylorWithinEval_succ,taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_one,hder,smul_eq_mul]
    ring
  rw [← hlin,hT]
  have hbound := hM z (hsub (uIoo_subset_uIcc_self hz))
  norm_num only [Nat.reduceAdd,Nat.factorial_two,Nat.cast_ofNat,abs_div,abs_mul,
    abs_of_nonneg (sq_nonneg (x-m)),abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  calc
    _ ≤ M*(x-m)^2/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbound (sq_nonneg _)) (by norm_num)
    _ = _ := by ring

theorem integral_linearization_remainder {f : ℝ → ℝ} {a b m M : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 f x)
    (hM : ∀ x ∈ Icc a b, |iteratedDeriv 2 f x| ≤ M)
    (hm : m ∈ Icc a b) :
    |(∫ x in a..b, f x) - ((b-a)*f m+deriv f m*((b-m)^2-(a-m)^2)/2)| ≤
      (M/2)*(((b-m)^3-(a-m)^3)/3) := by
  let L (x : ℝ) := f m+deriv f m*(x-m)
  let P (x : ℝ) := (M/2)*(x-m)^2
  have hC : ContinuousOn f (Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hi : IntervalIntegrable f volume a b := hC.intervalIntegrable_of_Icc hab
  have hL' : IntervalIntegrable L volume a b := hL.intervalIntegrable a b
  have hE : (∫ x in a..b, L x) = (b-a)*f m+deriv f m*((b-m)^2-(a-m)^2)/2 := by
    unfold L
    have hD : IntervalIntegrable (fun x => deriv f m*(x-m)) volume a b :=
      (show Continuous (fun x => deriv f m*(x-m)) by fun_prop).intervalIntegrable a b
    rw [intervalIntegral.integral_add intervalIntegrable_const hD,intervalIntegral.integral_const,
      smul_eq_mul,intervalIntegral.integral_const_mul]
    have he : (∫ x in a..b, x-m) = ((b-m)^2-(a-m)^2)/2 := by
      change (∫ x in a..b, (fun y : ℝ => y) (x-m)) = _
      rw [intervalIntegral.integral_comp_sub_right (fun y : ℝ => y) m]
      convert (integral_pow (n := 1) (a := a-m) (b := b-m)) using 1 <;> norm_num
    rw [he]
    ring
  rw [← hE,← intervalIntegral.integral_sub hi hL']
  calc
    _ ≤ ∫ x in a..b, |f x-L x| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ x in a..b, P x :=
      intervalIntegral.integral_mono_on hab (hi.sub hL').abs (hP.intervalIntegrable a b)
        (fun x hx => linearization_remainder hf hM hm hx)
    _ = _ := by
      unfold P
      rw [intervalIntegral.integral_const_mul]
      congr 1
      change (∫ x in a..b, (fun y : ℝ => y^2) (x-m)) = _
      rw [intervalIntegral.integral_comp_sub_right (fun y : ℝ => y^2) m]
      convert (integral_pow (n := 2) (a := a-m) (b := b-m)) using 1
      norm_num

/-- The midpoint error retains the constant from the integrated quadratic remainder. -/
theorem midpoint_rule_error {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 f x)
    (hM : ∀ x ∈ Icc a b, |iteratedDeriv 2 f x| ≤ M) :
    |(∫ x in a..b, f x) - (b-a)*f ((a+b)/2)| ≤ (b-a)^3*M/24 := by
  let m := (a+b)/2
  have hm : m ∈ Icc a b := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
  have h := integral_linearization_remainder hab hf hM hm
  have h₂ : (b-m)^2-(a-m)^2 = 0 := by dsimp [m]; ring
  have h₃ : (M/2)*(((b-m)^3-(a-m)^3)/3) = (b-a)^3*M/24 := by dsimp [m]; ring
  rw [h₂,h₃,mul_zero,zero_div,add_zero] at h
  exact h

theorem midpoint_increment_error {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 3 f x)
    (hM : ∀ x ∈ Icc a b, |iteratedDeriv 3 f x| ≤ M) :
    |f b-f a-(b-a)*deriv f ((a+b)/2)| ≤ (b-a)^3*M/24 := by
  have hdf : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 (deriv f) x :=
    fun x hx => (hf x hx).derivWithin (by norm_num)
  have h := midpoint_rule_error hab hdf (fun x hx => by
    rw [← iteratedDeriv_succ']
    exact hM x hx)
  have hfd : ∀ x ∈ Icc a b, HasDerivAt f (deriv f x) x :=
    fun x hx => ((hf x hx).differentiableAt (by norm_num)).hasDerivAt
  have Hint := HasDerivAt.continuousOn hfd
  have Hder : ContinuousOn (deriv f) (Icc a b) :=
    fun x hx => (hdf x hx).continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab Hint
    (fun x hx => hfd x ⟨hx.1.le,hx.2.le⟩) (Hder.intervalIntegrable_of_Icc hab)
  rwa [he] at h

/-- The midpoint rule retains the jump of the first derivative when a
continuous function has two smooth traces at its midpoint. -/
theorem midpoint_piecewise_error {f g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a ((a+b)/2), ContDiffAt ℝ 2 f x)
    (hg : ∀ x ∈ Icc ((a+b)/2) b, ContDiffAt ℝ 2 g x)
    (hM₁ : ∀ x ∈ Icc a ((a+b)/2), |iteratedDeriv 2 f x| ≤ M)
    (hM₂ : ∀ x ∈ Icc ((a+b)/2) b, |iteratedDeriv 2 g x| ≤ M)
    (heq : f ((a+b)/2) = g ((a+b)/2)) :
    let m := (a+b)/2
    |((∫ x in a..m, f x)+(∫ x in m..b, g x))-(b-a)*f m| ≤
      (b-a)^3*M/24 + (b-a)^2*|deriv g m-deriv f m|/8 := by
  dsimp only
  let m := (a+b)/2
  have ha : a ≤ m := by dsimp [m]; linarith only [hab]
  have hb : m ≤ b := by dsimp [m]; linarith only [hab]
  let R := (∫ x in a..m, f x)-((m-a)*f m-deriv f m*(a-m)^2/2)
  let S := (∫ x in m..b, g x)-((b-m)*g m+deriv g m*(b-m)^2/2)
  have hr := integral_linearization_remainder ha hf hM₁ (right_mem_Icc.mpr ha)
  have hs := integral_linearization_remainder hb hg hM₂ (left_mem_Icc.mpr hb)
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
    zero_sub,mul_neg,neg_div,← sub_eq_add_neg] at hr
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),sub_zero] at hs
  have hR : |R| ≤ (b-a)^3*M/48 := by
    refine hr.trans_eq ?_
    dsimp [m]
    ring
  have hS : |S| ≤ (b-a)^3*M/48 := by
    refine hs.trans_eq ?_
    dsimp [m]
    ring
  have hcalc : ((∫ x in a..m, f x)+(∫ x in m..b, g x))-(b-a)*f m =
      R+S+(deriv g m-deriv f m)*(b-a)^2/8 := by
    change f m = g m at heq
    dsimp only [R,S]
    rw [← heq]
    dsimp only [m]
    ring
  change |((∫ x in a..m, f x)+(∫ x in m..b, g x))-(b-a)*f m| ≤ _
  rw [hcalc]
  calc
    _ ≤ |R| + |S| + |(deriv g m-deriv f m)*(b-a)^2/8| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (b-a)^3*M/48+(b-a)^3*M/48 + (b-a)^2*|deriv g m-deriv f m|/8 := by
      have he : |(deriv g m-deriv f m)*(b-a)^2/8| = (b-a)^2*|deriv g m-deriv f m|/8 := by
        rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (b-a)),abs_of_pos (by norm_num : (0:ℝ)<8),
          mul_comm |deriv g m-deriv f m|]
      rw [he]
      exact add_le_add (add_le_add hR hS) le_rfl
    _ = _ := by ring

end
end PersymmetricExtremals.Chains.SineContinuum
