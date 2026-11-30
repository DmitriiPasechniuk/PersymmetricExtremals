import PersymmetricExtremals.Bessel.StieltjesDecay
import PersymmetricExtremals.Bessel.SpectralBounds

/-! The finite Stieltjes defect has a summable inverse-square bound,
so its full limit is the Bessel logarithmic-derivative defect.
The Riccati decay excludes any escaped first trace and proves
the exact infinite first Rayleigh sum.
Source: dominated convergence for finite and infinite resolvent observations.
-/
namespace PersymmetricExtremals.Bessel
noncomputable section
open Set Filter Real
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The exact difference between mass and a positive Stieltjes resolvent term.
-/
def resolventDefect (s x : ℝ) : ℝ := s*x^2/(1+s*x)

/-- The scalar resolvent defect is nonnegative and at most its quadratic numerator.
-/
theorem resolventDefect_bounds {s x : ℝ} (hs : 0≤s) (hx : 0≤x) :
    0≤resolventDefect s x ∧ resolventDefect s x≤s*x^2 := by
  have hd : 1≤1+s*x := by linarith [mul_nonneg hs hx]
  exact ⟨div_nonneg (mul_nonneg hs (sq_nonneg x)) (by linarith),
    div_le_self (mul_nonneg hs (sq_nonneg x)) hd⟩

/-- The scalar resolvent remainder is the difference between its mass and Stieltjes summand.
-/
theorem resolventDefect_difference {s x : ℝ} (hs : 0≤s) (hx : 0≤x) :
    x-x/(1+s*x)=resolventDefect s x := by
  unfold resolventDefect
  have hd : 1+s*x≠0 := ne_of_gt (by nlinarith [mul_nonneg hs hx] : 0<1+s*x)
  field_simp [hd]
  ring

/-- The Bessel logarithmic-derivative defect equals the convergent infinite spectral defect series.
-/
theorem stieltjes_defect_identity {a s : ℝ} (ha : -1<a) (hs : 0≤s) :
    stieltjes a 0-stieltjes a s=∑' k,resolventDefect s (edgeValue a ha k) := by
  have hb : (-1:ℝ)<0 := by norm_num
  let C := PersymmetricExtremals.Jacobi.traceBound a 0
  have hpoint (k : ℕ) : Tendsto
      (fun n : ℕ => resolventDefect s (PersymmetricExtremals.Jacobi.finiteLambdaAt a 0 ha hb n k)) atTop
      (𝓝 (resolventDefect s (edgeValue a ha k))) := by
    have hd : 1+s*edgeValue a ha k≠0 := ne_of_gt (by
      nlinarith [mul_nonneg hs ((edgeValue_properties ha).1 k).le])
    have hc : ContinuousAt (resolventDefect s) (edgeValue a ha k) := by
      unfold resolventDefect
      fun_prop (disch := exact hd)
    exact hc.tendsto.comp (PersymmetricExtremals.Jacobi.finiteLambdaAt_tendsto ha hb k)
  have h := tendsto_tsum_of_dominated_convergence
    ((inverse_square_majorant_summable C).mul_left s) hpoint (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn k
      rw [Real.norm_eq_abs,abs_of_nonneg (resolventDefect_bounds hs
        (PersymmetricExtremals.Jacobi.finiteLambdaAt_nonneg ha hb n k)).1]
      apply (resolventDefect_bounds hs (PersymmetricExtremals.Jacobi.finiteLambdaAt_nonneg ha hb n k)).2.trans
      have hp := pow_le_pow_left₀ (PersymmetricExtremals.Jacobi.finiteLambdaAt_nonneg ha hb n k)
        (PersymmetricExtremals.Jacobi.finiteLambdaAt_index_bound ha hb hn k) 2
      simpa only [div_pow] using mul_le_mul_of_nonneg_left hp hs)
  have he (n : ℕ) : (∑' k,resolventDefect s (PersymmetricExtremals.Jacobi.finiteLambdaAt a 0 ha hb n k))=
      (∑ i:Fin n,PersymmetricExtremals.Jacobi.finiteLambda a 0 ha hb n i)- PersymmetricExtremals.Jacobi.finiteStieltjes a 0 ha hb n s := by
    rw [PersymmetricExtremals.Jacobi.finiteLambdaAt_tsum ha hb n (resolventDefect s) (by simp [resolventDefect])]
    unfold PersymmetricExtremals.Jacobi.finiteStieltjes
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hx := PersymmetricExtremals.Jacobi.finiteLambdaAt_nonneg ha hb n i.val
    rw [PersymmetricExtremals.Jacobi.finiteLambdaAt_eq ha hb i.isLt] at hx
    exact (resolventDefect_difference hs hx).symm
  have hfun : (fun n : ℕ => ∑' k,resolventDefect s (PersymmetricExtremals.Jacobi.finiteLambdaAt a 0 ha hb n k))=
      fun n : ℕ => (∑ i:Fin n,PersymmetricExtremals.Jacobi.finiteLambda a 0 ha hb n i)- PersymmetricExtremals.Jacobi.finiteStieltjes a 0 ha hb n s :=
    funext he
  rw [hfun] at h
  have hlim := (PersymmetricExtremals.Jacobi.finiteLambda_sum_tendsto ha hb).sub
    (PersymmetricExtremals.Jacobi.finiteStieltjes_tendsto ha hb hs)
  rw [stieltjes_zero ha]
  exact (tendsto_nhds_unique h hlim).symm

/-- For every positive Bessel edge value, its scalar Stieltjes defect tends to that entire value at large positive parameter.
-/
theorem resolventDefect_tendsto {x : ℝ} (hx : 0<x) :
    Tendsto (fun s : ℝ => resolventDefect s x) atTop (𝓝 x) := by
  have h : Tendsto (fun s : ℝ => x^2/(s⁻¹+x)) atTop (𝓝 (x^2/x)) :=
    tendsto_const_nhds.div (by simpa only [zero_add] using tendsto_inv_atTop_zero.add_const x) hx.ne'
  rw [show x^2/x=x by rw [pow_two,mul_div_cancel_right₀ _ hx.ne']] at h
  apply (tendsto_congr' ?_).mpr h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  unfold resolventDefect
  have hd : 1+s*x≠0 := ne_of_gt (by positivity)
  field_simp [hs.ne',hx.ne',hd]

/-- The first Rayleigh sum of the infinite Bessel edge spectrum.
-/
theorem first_rayleigh_sum {a : ℝ} (ha : -1<a) :
    (∑' k,edgeValue a ha k)=1/(2*(a+1)) := by
  have h := tendsto_tsum_of_dominated_convergence (edgeValue_summable ha)
    (fun k => resolventDefect_tendsto ((edgeValue_properties ha).1 k)) (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs k
      rw [Real.norm_eq_abs,abs_of_nonneg (resolventDefect_bounds hs ((edgeValue_properties ha).1 k).le).1]
      unfold resolventDefect
      have hx := (edgeValue_properties ha).1 k
      apply (div_le_iff₀ (show 0<1+s*edgeValue a ha k by nlinarith [mul_nonneg hs hx.le])).mpr
      nlinarith)
  have he : (fun s : ℝ => ∑' k,resolventDefect s (edgeValue a ha k))=ᶠ[atTop]
      fun s : ℝ => stieltjes a 0-stieltjes a s := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    exact (stieltjes_defect_identity ha hs).symm
  have hlim := (tendsto_const_nhds (x := stieltjes a 0)).sub (stieltjes_tendsto_zero ha)
  simp only [sub_zero] at hlim
  exact (tendsto_nhds_unique (h.congr' he) hlim).trans (stieltjes_zero ha)

end
end PersymmetricExtremals.Bessel
