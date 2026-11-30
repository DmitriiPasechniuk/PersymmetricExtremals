import PersymmetricExtremals.Jacobi.FiniteTrace
import PersymmetricExtremals.Jacobi.FiniteSpectrum
import Mathlib.Analysis.SpecificLimits.Normed

/-! Both finite scaled Jacobi spectral sums are evaluated in closed form.
Their limits are the Bessel-edge mass and second trace expressions.
Source: the polynomial logarithmic derivative and its derivative.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Real Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The finite resolvent value in terms of the shifted inverse roots.
-/
theorem finiteLambda_shifted {a b : ℝ} (ha : -1<a) (hb : -1<b) {n : ℕ} (i : Fin n) :
    finiteLambda a b ha hb n i=(1/(2*(n:ℝ)^2))*(1/shiftedRoots a b ha hb n i) := by
  unfold finiteLambda finiteSigma
  rw [show (4:ℝ)*(n:ℝ)^2*shiftedRoots a b ha hb n i=
    2*(2*(n:ℝ)^2*shiftedRoots a b ha hb n i) by ring,div_mul_eq_div_div]
  norm_num only [div_self (by norm_num : (2:ℝ)≠0)]
  ring

/-- The finite scaled Jacobi resolvent trace has the exact formula.
-/
theorem finiteLambda_sum {a b : ℝ} (ha : -1<a) (hb : -1<b) {n : ℕ} (hn : 0<n) :
    (∑ i:Fin n,finiteLambda a b ha hb n i)=
      (1+(a+b+1)/(n:ℝ))/(2*(a+1)) := by
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  simp_rw [finiteLambda_shifted ha hb]
  rw [← Finset.mul_sum,shifted_inverse_root_sum ha hb]
  field_simp [hnR,show a+1≠0 by linarith]
  ring

/-- The finite scaled Jacobi mass tends to the Bessel-edge mass expression.
-/
theorem finiteLambda_sum_tendsto {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    Tendsto (fun n : ℕ => ∑ i:Fin n,finiteLambda a b ha hb n i) atTop (𝓝 (1/(2*(a+1)))) := by
  let G := fun x : ℝ => (1+(a+b+1)*x)/(2*(a+1))
  have hG : ContinuousAt G 0 := by unfold G; fun_prop
  have h := hG.tendsto.comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h0 : G 0=1/(2*(a+1)) := by simp only [G,mul_zero,add_zero]
  rw [h0] at h
  apply (tendsto_congr' ?_).mpr h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simpa only [G,div_eq_mul_inv,Function.comp_apply] using finiteLambda_sum ha hb hn

end
end PersymmetricExtremals.Jacobi
