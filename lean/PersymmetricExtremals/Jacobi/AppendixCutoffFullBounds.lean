import PersymmetricExtremals.Jacobi.AppendixCutoffAllSizesSeparation
import PersymmetricExtremals.Jacobi.AppendixCutoffSmoothBounds

namespace PersymmetricExtremals

open Real Set Filter PersymmetricExtremals.Finite.CosineModel
open scoped ContDiff Topology
noncomputable section

theorem appendix_smoothed_cutoff_constant_left {β : ℝ} (hβ : -1<β) (n : ℕ) {x : ℝ}
    (hx : x≤3/8) : appendixSmoothedCutoffProduct hβ n x=1 := by
  unfold appendixSmoothedCutoffProduct
  rw [appendix_cutoff_eq_zero hx,zero_mul,add_zero]

theorem appendix_smoothed_cutoff_plateau {β : ℝ} (hβ : -1<β) (n : ℕ) {x : ℝ}
    (hx : 1/2≤x) : appendixSmoothedCutoffProduct hβ n x=appendixCutoffProduct hβ n x := by
  unfold appendixSmoothedCutoffProduct
  rw [appendix_cutoff_eq_one hx,one_mul]
  ring

theorem appendix_smoothed_cutoff_all_sizes_pos {β : ℝ} (hβ : -1<β) (n : ℕ) (x : ℝ) :
    0<appendixSmoothedCutoffProduct hβ n x := by
  by_cases hx : x≤3/8
  · rw [appendix_smoothed_cutoff_constant_left hβ n hx]
    exact zero_lt_one
  have hx' := lt_of_not_ge hx
  have hP : 0<appendixCutoffProduct hβ n x := by
    unfold appendixCutoffProduct
    apply Finset.prod_pos
    intro i hi
    have hModel := (appendix_mem_cutoff_outer hβ).mp hi
    have hActual := appendix_cutoff_all_sizes_separation hβ i hi
    exact div_pos (sub_pos.mpr (by linarith only [hModel,hx'])) (sub_pos.mpr (hActual.trans hx'))
  obtain ⟨hη₀,hη₁⟩ := appendix_cutoff_bounds x
  unfold appendixSmoothedCutoffProduct
  by_cases hη : appendixCutoffFunction x=1
  · rw [hη,one_mul]
    linarith only [hP]
  have hη' : 0<1-appendixCutoffFunction x := sub_pos.mpr (lt_of_le_of_ne hη₁ hη)
  have he := mul_nonneg hη₀ hP.le
  nlinarith only [hη',he]

/-- The smoothed product is globally smooth at every chain size. -/
theorem appendix_smoothed_cutoff_contDiff_all_sizes {β : ℝ} (hβ : -1<β) (n : ℕ) :
    ContDiff ℝ ∞ (appendixSmoothedCutoffProduct hβ n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x<3/8
  · have h : ContDiffAt ℝ ∞ (fun _ : ℝ => (1:ℝ)) x := contDiffAt_const
    apply h.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with t ht
    exact appendix_smoothed_cutoff_constant_left hβ n ht.le
  have hx' : 3/8≤x := le_of_not_gt hx
  have hP : ContDiffAt ℝ ∞ (appendixCutoffProduct hβ n) x := by
    unfold appendixCutoffProduct
    apply contDiffAt_prod
    intro i hi
    let z₀ := (shiftedNodes hβ n).value i
    let z := (articleNodes β hβ (n+1)).value i
    have h₀ : ContDiffAt ℝ ∞ (fun y : ℝ => y-z₀) x := by fun_prop
    have h₁ : ContDiffAt ℝ ∞ (fun y : ℝ => y-z) x := by fun_prop
    exact h₀.div h₁ (sub_pos.mpr ((appendix_cutoff_all_sizes_separation hβ i hi).trans_le hx')).ne'
  change ContDiffAt ℝ ∞ (fun y : ℝ => 1+appendixCutoffFunction y*(appendixCutoffProduct hβ n y-1)) x
  exact contDiffAt_const.add (appendix_cutoff_contDiff.contDiffAt.mul (hP.sub contDiffAt_const))

private theorem appendix_cutoff_size_bound {β : ℝ} (hβ : -1<β) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ x : ℝ, x≤1 →
      let N := (n:ℝ)+1
      let G := appendixSmoothedCutoffProduct hβ n
      |G x-1|+|deriv G x|+|deriv (deriv G) x|≤C*(1+log N)/N^2 := by
  let N := (n:ℝ)+1
  let R := (1+log N)/N^2
  let G := appendixSmoothedCutoffProduct hβ n
  let F (x : ℝ) := |G x-1|+|deriv G x|+|deriv (deriv G) x|
  have hN : 0<N := by dsimp only [N]; positivity
  have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hR : 0<R := div_pos (add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hN₁)) (sq_pos_of_pos hN)
  have hCD := appendix_smoothed_cutoff_contDiff_all_sizes hβ n
  have hD : ContDiff ℝ 2 (deriv G) := (hCD.of_le (by simp : (3:ℕ∞)≤∞)).deriv'
  have hF : Continuous F :=
    ((hCD.continuous.sub continuous_const).abs.add (hCD.continuous_deriv (by simp)).abs).add
      (hD.continuous_deriv (by norm_num)).abs
  obtain ⟨U,hU⟩ := (isCompact_Icc (a := (3/8:ℝ)) (b := 1)).image hF |>.bddAbove
  let A := max 1 U
  have hA : 0<A := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨A/R,div_pos hA hR,?_⟩
  intro x hx
  have hF' : F x≤A := by
    by_cases hh : x<3/8
    · have hGt : G=ᶠ[𝓝 x] (fun _ : ℝ => (1:ℝ)) := by
        filter_upwards [Iio_mem_nhds hh] with t ht
        exact appendix_smoothed_cutoff_constant_left hβ n ht.le
      have hDx : deriv G x=0 := hGt.deriv_eq.trans (deriv_const _ _)
      have hDt : deriv G=ᶠ[𝓝 x] (fun _ : ℝ => 0) := by
        filter_upwards [Iio_mem_nhds hh] with t ht
        have H : G=ᶠ[𝓝 t] (fun _ : ℝ => (1:ℝ)) := by
          filter_upwards [Iio_mem_nhds ht] with u hu
          exact appendix_smoothed_cutoff_constant_left hβ n hu.le
        exact H.deriv_eq.trans (deriv_const _ _)
      have hEq : G x=1 := appendix_smoothed_cutoff_constant_left hβ n hh.le
      dsimp only [F]
      rw [hEq,hDx,hDt.deriv_eq,deriv_const,
        sub_self,abs_zero,add_zero,add_zero]
      exact hA.le
    · exact (hU ⟨x,⟨le_of_not_gt hh,hx⟩,rfl⟩).trans (le_max_right _ _)
  change F x≤(A/R)*(1+log N)/N^2
  exact hF'.trans_eq (by rw [mul_div_assoc]; change A=(A/R)*R; rw [div_mul_cancel₀ _ hR.ne'])

/-- The full smoothed-product estimate, with the positive log correction for all printed sizes. -/
theorem appendix_smoothed_cutoff_bound {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ x : ℝ, x≤1 →
      let N := (n:ℝ)+1
      let G := appendixSmoothedCutoffProduct hβ n
      |G x-1|+|deriv G x|+|deriv (deriv G) x|≤C*(1+log N)/N^2 := by
  obtain ⟨C,hC,m,hEventual⟩ := appendix_smoothed_cutoff_bound_eventually hβ
  choose A hA hSmall using appendix_cutoff_size_bound hβ
  let D := C+∑ j ∈ Finset.range m, A j
  have hD : C≤D := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hA i).le)
  have hDA (j : ℕ) (hj : j<m) : A j≤D :=
    (Finset.single_le_sum (fun i _ => (hA i).le) (Finset.mem_range.mpr hj)).trans
      (le_add_of_nonneg_left hC.le)
  refine ⟨D,hC.trans_le hD,?_⟩
  intro n x hx
  have hR : 0≤1+log ((n:ℝ)+1) :=
    add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  by_cases hn : m≤n
  · exact (hEventual n hn x hx).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD hR) (sq_nonneg _))
  · exact (hSmall n x hx).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hDA n (lt_of_not_ge hn)) hR) (sq_nonneg _))

end
end PersymmetricExtremals
