import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

namespace PersymmetricExtremals

open Real Filter Set
open scoped Topology
noncomputable section

def appendixCutoffLogTerm (u v x : ℝ) : ℝ := log (x-u)-log (x-v)

def appendixCutoffLogFirst (u v x : ℝ) : ℝ := (x-u)⁻¹-(x-v)⁻¹

def appendixCutoffLogSecond (u v x : ℝ) : ℝ := -((x-u)^2)⁻¹+((x-v)^2)⁻¹

theorem appendix_cutoff_log_hasDerivAt {u v x : ℝ} (hu : u<x) (hv : v<x) :
    HasDerivAt (appendixCutoffLogTerm u v) (appendixCutoffLogFirst u v x) x := by
  have h₁ := HasDerivAt.comp_sub_const x u (Real.hasDerivAt_log (sub_pos.mpr hu).ne')
  have h₂ := HasDerivAt.comp_sub_const x v (Real.hasDerivAt_log (sub_pos.mpr hv).ne')
  exact h₁.sub h₂

theorem appendix_cutoff_log_first_hasDerivAt {u v x : ℝ} (hu : u<x) (hv : v<x) :
    HasDerivAt (appendixCutoffLogFirst u v) (appendixCutoffLogSecond u v x) x := by
  have h₁ := HasDerivAt.comp_sub_const x u (hasDerivAt_inv (sub_pos.mpr hu).ne')
  have h₂ := HasDerivAt.comp_sub_const x v (hasDerivAt_inv (sub_pos.mpr hv).ne')
  have H := h₁.sub h₂
  change HasDerivAt (appendixCutoffLogFirst u v) (-((x-u)^2)⁻¹- -((x-v)^2)⁻¹) x at H
  rwa [sub_neg_eq_add] at H

private theorem log_difference_bound {A B : ℝ} (hA : 1/10≤A) (hB : 1/10≤B) :
    |log A-log B|≤10*|A-B| := by
  have hA₀ : 0<A := (by norm_num : (0:ℝ)<1/10).trans_le hA
  have hB₀ : 0<B := (by norm_num : (0:ℝ)<1/10).trans_le hB
  have h (X Y : ℝ) (hx : 0<X) (hy : (1/10:ℝ)≤Y) :
      log X-log Y≤10*|X-Y| := by
    have hy₀ : 0<Y := (by norm_num : (0:ℝ)<1/10).trans_le hy
    rw [← log_div hx.ne' hy₀.ne']
    calc
      _ ≤ X/Y-1 := log_le_sub_one_of_pos (div_pos hx hy₀)
      _ = (X-Y)/Y := by rw [sub_div,div_self hy₀.ne']
      _ ≤ |X-Y|/Y := div_le_div_of_nonneg_right (le_abs_self _) hy₀.le
      _ ≤ |X-Y|/(1/10) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hy
      _ = _ := by ring
  apply abs_le.mpr
  refine ⟨?_,h A B hA₀ hB⟩
  have H := h B A hB₀ hA
  rw [abs_sub_comm B A] at H
  linarith only [H]

private theorem inverse_difference_bound {A B : ℝ} (hA : 1/10≤A) (hB : 1/10≤B) :
    |A⁻¹-B⁻¹|≤100*|A-B| := by
  have hA₀ : 0<A := (by norm_num : (0:ℝ)<1/10).trans_le hA
  have hB₀ : 0<B := (by norm_num : (0:ℝ)<1/10).trans_le hB
  rw [show A⁻¹-B⁻¹=(B-A)/(A*B) by field_simp [hA₀.ne',hB₀.ne'],
    abs_div,abs_of_pos (mul_pos hA₀ hB₀),abs_sub_comm B A]
  calc
    _ ≤ |A-B|/(1/100) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
      (by
        have H := mul_le_mul hA hB (by norm_num : (0:ℝ)≤1/10) hA₀.le
        nlinarith only [H])
    _ = _ := by ring

private theorem inverse_square_difference_bound {A B : ℝ} (hA : 1/10≤A) (hB : 1/10≤B) :
    |-((A^2)⁻¹)+((B^2)⁻¹)|≤2000*|A-B| := by
  have hA₀ : 0<A := (by norm_num : (0:ℝ)<1/10).trans_le hA
  have hB₀ : 0<B := (by norm_num : (0:ℝ)<1/10).trans_le hB
  have hC (X : ℝ) (hX : (1/10:ℝ)≤X) : X⁻¹≤10 := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) hX).trans_eq (by norm_num)
  have hS : A⁻¹+B⁻¹≤20 := by linarith only [hC A hA,hC B hB]
  have hNonneg : 0≤A⁻¹+B⁻¹ := add_nonneg (inv_nonneg.mpr hA₀.le) (inv_nonneg.mpr hB₀.le)
  rw [show -((A^2)⁻¹)+((B^2)⁻¹)=(B⁻¹-A⁻¹)*(A⁻¹+B⁻¹) by rw [← inv_pow,← inv_pow]; ring,
    abs_mul,abs_of_nonneg hNonneg,abs_sub_comm B⁻¹ A⁻¹]
  calc
    _ ≤ (100*|A-B|)*20 := mul_le_mul (inverse_difference_bound hA hB) hS hNonneg (by positivity)
    _ = _ := by ring

/-- One log factor and both of its derivatives have the scale of the node displacement. -/
theorem appendix_cutoff_log_term_bounds {u v x : ℝ} (hu : 1/10≤x-u) (hv : 1/10≤x-v) :
    |appendixCutoffLogTerm u v x|+|deriv (appendixCutoffLogTerm u v) x|+
      |deriv (deriv (appendixCutoffLogTerm u v)) x|≤2110*|v-u| := by
  have hu₀ : u<x := sub_pos.mp ((by norm_num : (0:ℝ)<1/10).trans_le hu)
  have hv₀ : v<x := sub_pos.mp ((by norm_num : (0:ℝ)<1/10).trans_le hv)
  have h₁ := (appendix_cutoff_log_hasDerivAt hu₀ hv₀).deriv
  have hEv : deriv (appendixCutoffLogTerm u v)=ᶠ[𝓝 x] appendixCutoffLogFirst u v := by
    have hOpen := isOpen_Ioi.mem_nhds (show x∈Ioi (max u v) from max_lt hu₀ hv₀)
    filter_upwards [hOpen] with y hy
    exact (appendix_cutoff_log_hasDerivAt ((le_max_left _ _).trans_lt hy) ((le_max_right _ _).trans_lt hy)).deriv
  have h₂ := ((appendix_cutoff_log_first_hasDerivAt hu₀ hv₀).congr_of_eventuallyEq hEv).deriv
  rw [h₁,h₂]
  have hL := log_difference_bound hu hv
  have hD := inverse_difference_bound hu hv
  have hS := inverse_square_difference_bound hu hv
  rw [show (x-u)-(x-v)=v-u by ring] at hL hD hS
  exact (add_le_add (add_le_add hL hD) hS).trans_eq (by ring)

end
end PersymmetricExtremals
