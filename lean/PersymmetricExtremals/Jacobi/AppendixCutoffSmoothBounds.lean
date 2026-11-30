import PersymmetricExtremals.Jacobi.AppendixCutoffProductDerivatives

namespace PersymmetricExtremals

open Real Set Filter PersymmetricExtremals.Finite.CosineModel
open scoped ContDiff Topology
noncomputable section

private theorem append_cutoff_bounded_derivatives :
    ∃ M > (0:ℝ), ∀ x∈Icc (3/8:ℝ) 1,
      |deriv appendixCutoffFunction x|+|deriv (deriv appendixCutoffFunction) x|≤M := by
  have hCD : ContDiff ℝ 3 appendixCutoffFunction := appendix_cutoff_contDiff.of_le (by simp)
  have h₁ : Continuous (deriv appendixCutoffFunction) := hCD.continuous_deriv (by norm_num)
  have hD₂ : ContDiff ℝ 2 (deriv appendixCutoffFunction) := hCD.deriv'
  have h₂ : Continuous (deriv (deriv appendixCutoffFunction)) :=
    hD₂.continuous_deriv (by norm_num)
  let f (x : ℝ) := |deriv appendixCutoffFunction x|+|deriv (deriv appendixCutoffFunction) x|
  have hF : Continuous f := h₁.abs.add h₂.abs
  obtain ⟨A,hA⟩ := (isCompact_Icc.image hF).bddAbove
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx
  exact (hA ⟨x,hx,rfl⟩).trans (le_max_right _ _)

theorem appendix_exp_sub_one_bound {x D : ℝ} (hD : 0≤D) (hx : x≤D) :
    |exp x-1|≤exp D*|x| := by
  by_cases h : 0≤x
  · have hE : 1≤exp x := one_le_exp h
    have hA := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
    have hEq : exp x*exp (-x)=1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    rw [hEq] at hA
    rw [abs_of_nonneg (sub_nonneg.mpr hE),abs_of_nonneg h]
    exact (by nlinarith only [hA] : exp x-1≤exp x*x).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) h)
  · have hx₀ : x≤0 := le_of_not_ge h
    rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr hx₀)),abs_of_nonpos hx₀]
    have h₁ : -(exp x-1)≤ -x := by linarith only [add_one_le_exp x]
    exact h₁.trans (le_mul_of_one_le_left (neg_nonneg.mpr hx₀) (one_le_exp hD))

/-- The smoothed product estimate at all sizes reached by the separated-factor proof. -/
theorem appendix_smoothed_cutoff_bound_eventually {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∃ n₀ : ℕ, ∀ n≥n₀, ∀ x : ℝ, x≤1 →
      let N := (n:ℝ)+1
      let G := appendixSmoothedCutoffProduct hβ n
      |G x-1|+|deriv G x|+|deriv (deriv G) x|≤C*(1+log N)/N^2 := by
  obtain ⟨A,hA,m,hLog⟩ := appendix_cutoff_log_bounds hβ
  obtain ⟨k,hSep⟩ := appendix_cutoff_outer_separation hβ
  obtain ⟨M,hM,hEta⟩ := append_cutoff_bounded_derivatives
  let D := exp A*(1+A)
  let C := (1+2*M)*D*A
  have hD : 0<D := by dsimp only [D]; positivity
  refine ⟨C,by dsimp only [C]; positivity,max m k,?_⟩
  intro n hn x hx
  let N := (n:ℝ)+1
  let R := (1+log N)/N^2
  let P := appendixCutoffProduct hβ n
  let F (x : ℝ) := log (P x)
  let G := appendixSmoothedCutoffProduct hβ n
  let η := appendixCutoffFunction
  have hN : 0<N := by dsimp only [N]; positivity
  have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hR : 0≤R := div_nonneg (add_nonneg zero_le_one (log_nonneg hN₁)) (sq_nonneg N)
  have hR₁ : R≤1 := by
    apply (div_le_one (sq_pos_of_pos hN)).mpr
    have H := mul_le_mul_of_nonneg_right hN₁ hN.le
    nlinarith only [H,log_le_sub_one_of_pos hN]
  by_cases hx₀ : x<3/8
  · have hOne (y : ℝ) (hy : y<3/8) : G y=1 := by
      change 1+appendixCutoffFunction y*(appendixCutoffProduct hβ n y-1)=_
      rw [appendix_cutoff_eq_zero hy.le,zero_mul,add_zero]
    have hD₁ (y : ℝ) (hy : y<3/8) : deriv G y=0 := by
      have H : G=ᶠ[𝓝 y] (fun _ : ℝ => 1) := by
        filter_upwards [Iio_mem_nhds hy] with t ht
        exact hOne t ht
      rw [H.deriv_eq,deriv_const]
    have H : deriv G=ᶠ[𝓝 x] (fun _ : ℝ => 0) := by
      filter_upwards [Iio_mem_nhds hx₀] with t ht
      exact hD₁ t ht
    change |G x-1|+|deriv G x|+|deriv (deriv G) x|≤C*(1+log N)/N^2
    rw [hOne x hx₀,sub_self,hD₁ x hx₀,H.deriv_eq,deriv_const,abs_zero,add_zero,add_zero]
    exact div_nonneg (mul_nonneg (by dsimp only [C]; positivity)
      (add_nonneg zero_le_one (log_nonneg hN₁))) (sq_nonneg N)
  have hX : 3/8≤x := le_of_not_gt hx₀
  have hSeparation i hi := hSep n ((le_max_right _ _).trans hn) i hi x hX
  have hF : |F x|+|deriv F x|+|deriv (deriv F) x|≤A*R := by
    have H := (hLog n ((le_max_left _ _).trans hn) x hX).2
    exact H.trans_eq (by dsimp only [R]; ring)
  obtain ⟨hPExp,hP₁,hP₂,hG₁,hG₂⟩ := appendix_cutoff_product_derivatives hβ n x hSeparation
  change P x=exp (F x) at hPExp
  change deriv P x=P x*deriv F x at hP₁
  change deriv (deriv P) x=P x*(deriv F x^2+deriv (deriv F) x) at hP₂
  change deriv G x=deriv η x*(P x-1)+η x*deriv P x at hG₁
  change deriv (deriv G) x=deriv (deriv η) x*(P x-1)+2*deriv η x*deriv P x+
    η x*deriv (deriv P) x at hG₂
  have hFA : |F x|+|deriv F x|+|deriv (deriv F) x|≤A :=
    hF.trans (mul_le_of_le_one_right hA.le hR₁)
  have hFab : F x≤A := by
    linarith only [hFA,le_abs_self (F x),abs_nonneg (deriv F x),abs_nonneg (deriv (deriv F) x)]
  have hF₁ : |deriv F x|≤A := by linarith only [hFA,abs_nonneg (F x),abs_nonneg (deriv (deriv F) x)]
  have hPpos : 0<P x := hPExp ▸ exp_pos _
  have hPE : P x≤exp A := hPExp.trans_le (exp_le_exp.mpr hFab)
  have hPV : |P x-1|≤exp A*|F x| := by rw [hPExp]; exact appendix_exp_sub_one_bound hA.le hFab
  have hPD : |deriv P x|≤exp A*|deriv F x| := by
    rw [hP₁,abs_mul,abs_of_pos hPpos]
    exact mul_le_mul_of_nonneg_right hPE (abs_nonneg _)
  have hPSq : |deriv F x|^2≤A*|deriv F x| := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hF₁ (abs_nonneg _)
  have hPD₂ : |deriv (deriv P) x|≤exp A*(A*|deriv F x|+|deriv (deriv F) x|) := by
    rw [hP₂,abs_mul,abs_of_pos hPpos]
    refine ((mul_le_mul_of_nonneg_left (abs_add_le _ _) hPpos.le).trans ?_)
    rw [abs_of_nonneg (sq_nonneg (deriv F x)),← sq_abs]
    exact mul_le_mul hPE (add_le_add hPSq le_rfl)
      (add_nonneg (sq_nonneg _) (abs_nonneg _)) (exp_pos _).le
  have hPnorm : |P x-1|+|deriv P x|+|deriv (deriv P) x|≤D*(A*R) := by
    refine (add_le_add (add_le_add hPV hPD) hPD₂).trans ?_
    have hE₀ := mul_nonneg (mul_nonneg (exp_pos A).le hA.le) (abs_nonneg (F x))
    have hE₁ := mul_nonneg (mul_nonneg (exp_pos A).le hA.le) (abs_nonneg (deriv (deriv F) x))
    have HE := mul_le_mul_of_nonneg_left hF hD.le
    dsimp only [D] at HE
    nlinarith only [hE₀,hE₁,HE]
  obtain ⟨hη₀,hη₁⟩ := appendix_cutoff_bounds x
  have hηB : |deriv η x|+|deriv (deriv η) x|≤M := hEta x ⟨hX,hx⟩
  have hη' : |deriv η x|≤M := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hηB
  have hη'' : |deriv (deriv η) x|≤M := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hηB
  have hGV : |G x-1|≤|P x-1| := by
    rw [show G x-1=η x*(P x-1) by dsimp only [G,appendixSmoothedCutoffProduct,η,P]; ring,
      abs_mul,abs_of_nonneg hη₀]
    exact mul_le_of_le_one_left (abs_nonneg _) hη₁
  have hGD : |deriv G x|≤M*|P x-1|+|deriv P x| := by
    rw [hG₁]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hη₀]
    exact add_le_add (mul_le_mul_of_nonneg_right hη' (abs_nonneg _))
      (mul_le_of_le_one_left (abs_nonneg _) hη₁)
  have hGD₂ : |deriv (deriv G) x|≤M*|P x-1|+2*M*|deriv P x|+|deriv (deriv P) x| := by
    rw [hG₂]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hη₀,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hη'' (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη' (by norm_num)) (abs_nonneg _)))
      (mul_le_of_le_one_left (abs_nonneg _) hη₁)
  change |G x-1|+|deriv G x|+|deriv (deriv G) x|≤C*(1+log N)/N^2
  refine (add_le_add (add_le_add hGV hGD) hGD₂).trans ?_
  calc
    _ = (1+2*M)*|P x-1|+(1+2*M)*|deriv P x|+|deriv (deriv P) x| := by ring
    _ ≤ (1+2*M)*(|P x-1|+|deriv P x|+|deriv (deriv P) x|) := by
      have H := mul_nonneg (by positivity : 0≤2*M) (abs_nonneg (deriv (deriv P) x))
      nlinarith only [H]
    _ ≤ (1+2*M)*(D*(A*R)) := mul_le_mul_of_nonneg_left hPnorm (by positivity)
    _ = _ := by dsimp only [C,R]; ring

end
end PersymmetricExtremals
