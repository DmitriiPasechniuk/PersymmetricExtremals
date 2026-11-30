import PersymmetricExtremals.Jacobi.AppendixPowerWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

namespace PersymmetricExtremals

open Real Set MeasureTheory
noncomputable section

/-- The concrete periodic weight in the averaging and sampling argument. -/
def appendixAngularWeight (a b t : ℝ) : ℝ :=
  |sin (t/2)|^a*|cos (t/2)|^b

/-- The integral average with the exact printed normalization. -/
def appendixAngularAverage (a b : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (j:ℝ)*∫ u in t-1/(j:ℝ)..t+1/(j:ℝ), appendixAngularWeight a b u

theorem appendix_angular_weight_nonneg (a b t : ℝ) : 0≤appendixAngularWeight a b t :=
  mul_nonneg (rpow_nonneg (abs_nonneg _) _) (rpow_nonneg (abs_nonneg _) _)

private theorem measurable_nonnegative_rpow {f : ℝ → ℝ} (hf : Measurable f) (h : ∀ x, 0≤f x)
    (r : ℝ) : Measurable (fun x => f x^r) := by
  classical
  let S : Set ℝ := f ⁻¹' {0}
  let g (x : ℝ) := exp (log (f x)*r)
  have hS : MeasurableSet S := hf (measurableSet_singleton 0)
  have hg : Measurable g := Real.measurable_exp.comp ((Real.measurable_log.comp hf).mul_const r)
  have hEq : (fun x => f x^r)=S.piecewise (fun _ => (0:ℝ)^r) g := by
    funext x
    by_cases hx : f x=0
    · rw [Set.piecewise_eq_of_mem S (fun _ => (0:ℝ)^r) g (show x∈S from hx),hx]
    · rw [Set.piecewise_eq_of_notMem S (fun _ => (0:ℝ)^r) g (show x∉S from hx),rpow_def_of_pos
        (lt_of_le_of_ne (h x) (Ne.symm hx))]
  rw [hEq]
  exact Measurable.piecewise hS measurable_const hg

theorem appendix_angular_weight_measurable (a b : ℝ) :
    Measurable (appendixAngularWeight a b) := by
  exact (measurable_nonnegative_rpow (by fun_prop : Measurable (fun x : ℝ => |sin (x/2)|))
    (fun _ => abs_nonneg _) a).mul
    (measurable_nonnegative_rpow (by fun_prop : Measurable (fun x : ℝ => |cos (x/2)|))
    (fun _ => abs_nonneg _) b)

theorem appendix_angular_weight_periodic (a b : ℝ) :
    Function.Periodic (appendixAngularWeight a b) (2*π) := by
  intro t
  unfold appendixAngularWeight
  rw [show (t+2*π)/2=t/2+π by ring,sin_add_pi,cos_add_pi,abs_neg,abs_neg]

theorem appendix_angular_weight_even (a b : ℝ) :
    Function.Even (appendixAngularWeight a b) := by
  intro t
  unfold appendixAngularWeight
  rw [neg_div,sin_neg,cos_neg,abs_neg]

theorem appendix_angular_weight_reflect (a b t : ℝ) :
    appendixAngularWeight a b (π-t)=appendixAngularWeight b a t := by
  unfold appendixAngularWeight
  rw [sub_div,sin_pi_div_two_sub,cos_pi_div_two_sub,mul_comm]

private theorem angular_sine_half_compare {x : ℝ} (hx : |x|≤π) :
    (1/π)*|x|≤|sin (x/2)| ∧ |sin (x/2)|≤(1/2)*|x| := by
  have hHalf₀ : 0≤|x|/2 := by positivity
  have hHalf₁ : |x|/2≤π/2 := div_le_div_of_nonneg_right hx (by norm_num)
  have hP : 0≤sin (|x|/2) := sin_nonneg_of_nonneg_of_le_pi hHalf₀
    (by linarith only [hHalf₁,pi_pos])
  have he : |sin (x/2)|=sin (|x|/2) := by
    by_cases h : 0≤x
    · rw [abs_of_nonneg h] at hP ⊢
      exact abs_of_nonneg hP
    · rw [abs_of_nonpos (le_of_not_ge h),neg_div,sin_neg] at hP ⊢
      exact abs_of_nonpos (neg_nonneg.mp hP)
  rw [he]
  constructor
  · exact ((by ring : (1/π)*|x|=(2/π)*(|x|/2)).le).trans (mul_le_sin hHalf₀ hHalf₁)
  · exact (sin_le hHalf₀).trans_eq (by ring)

private theorem angular_cos_half_near {x : ℝ} (hx : |x|≤3/2) :
    (1/2:ℝ)≤|cos (x/2)| ∧ |cos (x/2)|≤1 := by
  have hX : |x|/2≤π/3 := by linarith only [hx,pi_gt_three]
  have h₀ : |x|/2∈Icc (0:ℝ) π := ⟨by positivity,by linarith only [hX,pi_pos]⟩
  have h₁ : π/3∈Icc (0:ℝ) π := ⟨by positivity,by linarith only [pi_pos]⟩
  have hCos : 1/2≤cos (|x|/2) := by
    rw [← cos_pi_div_three]
    exact strictAntiOn_cos.antitoneOn h₀ h₁ hX
  have hEq : cos (|x|/2)=cos (x/2) := by
    rw [← cos_abs (x := x/2),abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  rw [hEq] at hCos
  rw [abs_of_nonneg ((by norm_num : (0:ℝ)≤1/2).trans hCos)]
  exact ⟨hCos,cos_le_one _⟩

private theorem nonnegative_power_comparison {x y a b : ℝ} (hy : 0≤y) (ha : 0<a)
    (hL : a*y≤x) (hU : x≤b*y) (r : ℝ) :
    min (a^r) (b^r)*y^r≤x^r ∧ x^r≤max (a^r) (b^r)*y^r := by
  rcases hy.eq_or_lt with h|h
  · have hY : y=0 := h.symm
    rw [hY,mul_zero] at hL hU
    have hX : x=0 := le_antisymm hU hL
    by_cases hr : r=0
    · simp only [hr,rpow_zero,min_self,max_self,one_mul,le_rfl,and_self]
    · simp only [hX,hY,zero_rpow hr,mul_zero,le_rfl,and_self]
  · exact positive_power_comparison h ha hL hU r

theorem appendix_angular_weight_near (a b : ℝ) :
    ∃ L U : ℝ, 0<L ∧ 0<U ∧ ∀ x : ℝ, |x|≤3/2 →
      L*|x|^a≤appendixAngularWeight a b x ∧ appendixAngularWeight a b x≤U*|x|^a := by
  let L₁ := min ((1/π)^a) ((1/2)^a)
  let U₁ := max ((1/π)^a) ((1/2)^a)
  let L₂ := min ((1/2)^b) ((1:ℝ)^b)
  let U₂ := max ((1/2)^b) ((1:ℝ)^b)
  have hL₁ : 0<L₁ := lt_min (rpow_pos_of_pos (by positivity) _) (rpow_pos_of_pos (by norm_num) _)
  have hU₁ : 0<U₁ := (rpow_pos_of_pos (by positivity : 0<1/π) a).trans_le (le_max_left _ _)
  have hL₂ : 0<L₂ := lt_min (rpow_pos_of_pos (by norm_num) _) (rpow_pos_of_pos zero_lt_one _)
  have hU₂ : 0<U₂ := (rpow_pos_of_pos zero_lt_one b).trans_le (le_max_right _ _)
  refine ⟨L₁*L₂,U₁*U₂,mul_pos hL₁ hL₂,mul_pos hU₁ hU₂,?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := angular_sine_half_compare (hx.trans (by linarith only [pi_gt_three]))
  obtain ⟨h₃,h₄⟩ := angular_cos_half_near hx
  obtain ⟨hA,hB⟩ := nonnegative_power_comparison (abs_nonneg x) (by positivity) h₁ h₂ a
  have hComp := positive_power_comparison (y := (1:ℝ)) (a := 1/2) (b := 1)
    zero_lt_one (by norm_num) (by simpa only [mul_one] using h₃) (by simpa only [mul_one] using h₄) b
  have hC : L₂≤|cos (x/2)|^b := by
    simpa only [L₂,one_rpow,mul_one] using hComp.1
  have hD : |cos (x/2)|^b≤U₂ := by
    simpa only [U₂,one_rpow,mul_one] using hComp.2
  change (L₁*L₂)*|x|^a≤|sin (x/2)|^a*|cos (x/2)|^b ∧
    |sin (x/2)|^a*|cos (x/2)|^b≤(U₁*U₂)*|x|^a
  constructor
  · rw [mul_right_comm]
    exact mul_le_mul hA hC hL₂.le (rpow_nonneg (abs_nonneg _) _)
  · rw [mul_right_comm U₁]
    exact mul_le_mul hB hD (rpow_nonneg (abs_nonneg _) _) (mul_nonneg hU₁.le (rpow_nonneg (abs_nonneg _) _))

theorem appendix_angular_weight_middle (a b : ℝ) :
    ∃ L U : ℝ, 0<L ∧ 0<U ∧ ∀ x∈Icc (1/2:ℝ) (π-1/2),
      L≤appendixAngularWeight a b x ∧ appendixAngularWeight a b x≤U := by
  let c := 1/(2*π)
  let L₁ := min (c^a) 1
  let U₁ := max (c^a) 1
  let L₂ := min (c^b) 1
  let U₂ := max (c^b) 1
  have hc : 0<c := by dsimp only [c]; positivity
  have hL₁ : 0<L₁ := lt_min (rpow_pos_of_pos hc _) zero_lt_one
  have hU₁ : 0<U₁ := zero_lt_one.trans_le (le_max_right _ _)
  have hL₂ : 0<L₂ := lt_min (rpow_pos_of_pos hc _) zero_lt_one
  have hU₂ : 0<U₂ := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨L₁*L₂,U₁*U₂,mul_pos hL₁ hL₂,mul_pos hU₁ hU₂,?_⟩
  have hSin (x : ℝ) (hx : x∈Icc (1/2:ℝ) (π-1/2)) : c≤|sin (x/2)| := by
    have hX : 0≤x := (by norm_num : (0:ℝ)≤1/2).trans hx.1
    have hX₁ : |x|≤π := by rw [abs_of_nonneg hX]; linarith only [hx.2]
    have h := (angular_sine_half_compare hX₁).1
    rw [abs_of_nonneg hX] at h
    have he : c=(1/π)*(1/2) := by dsimp only [c]; ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left hx.1 (by positivity)).trans h
  intro x hx
  have hCos : c≤|cos (x/2)| := by
    have hRefl : π-x∈Icc (1/2:ℝ) (π-1/2) :=
      ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    have h := hSin (π-x) hRefl
    rwa [sub_div,sin_pi_div_two_sub] at h
  have hSin' := positive_power_comparison (y := (1:ℝ)) (b := 1)
    zero_lt_one hc (by simpa only [mul_one] using hSin x hx) (by simpa only [mul_one] using abs_sin_le_one (x/2)) a
  have hCos' := positive_power_comparison (y := (1:ℝ)) (b := 1)
    zero_lt_one hc (by simpa only [mul_one] using hCos) (by simpa only [mul_one] using abs_cos_le_one (x/2)) b
  simp only [one_rpow,mul_one] at hSin' hCos'
  exact ⟨mul_le_mul hSin'.1 hCos'.1 hL₂.le (rpow_nonneg (abs_nonneg _) _),
    mul_le_mul hSin'.2 hCos'.2 (rpow_nonneg (abs_nonneg _) _) hU₁.le⟩

end
end PersymmetricExtremals
