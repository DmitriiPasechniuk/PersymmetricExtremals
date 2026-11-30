import PersymmetricExtremals.Jacobi.AppendixAngularApproximationKernel
import PersymmetricExtremals.Jacobi.AppendixAngularWeightDoubling
import Mathlib.Analysis.SpecificLimits.Basic

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory Filter
noncomputable section

private theorem angular_weight_integrable_reflected {a b : ℝ} (ha : -1<a) (hb : -1<b)
    (t l u : ℝ) : IntervalIntegrable (fun s => appendixAngularWeight a b (t-s)) volume l u := by
  have H := (appendix_angular_weight_integrable ha hb (t-l) (t-u)).comp_sub_left t
  simpa only [sub_sub_cancel] using H

private theorem angular_weight_window_reflected (a b t r : ℝ) :
    (∫ s in (-r)..r, appendixAngularWeight a b (t-s))=
      ∫ u in t-r..t+r, appendixAngularWeight a b u := by
  rw [intervalIntegral.integral_comp_sub_left,sub_neg_eq_add]

/-- Repeated doubling on a concrete sequence of centered angular windows. -/
theorem appendix_angular_window_dyadic {a b : ℝ} {D : ℝ} (hD : 0<D)
    (hDoubling : ∀ t r : ℝ, 0<r →
      (∫ u in t-2*r..t+2*r, appendixAngularWeight a b u)≤
        D*(∫ u in t-r..t+r, appendixAngularWeight a b u))
    (t : ℝ) {r : ℝ} (hr : 0<r) (k : ℕ) :
    (∫ u in t-(2:ℝ)^k*r..t+(2:ℝ)^k*r, appendixAngularWeight a b u)≤
      D^k*(∫ u in t-r..t+r, appendixAngularWeight a b u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have H := hDoubling t ((2:ℝ)^k*r) (by positivity)
    have hEq : (2:ℝ)^(k+1)*r=2*(2:ℝ)^k*r := by rw [pow_succ]; ring
    have hEq' : 2*(2:ℝ)^k*r=2*((2:ℝ)^k*r) := by ring
    rw [hEq,hEq']
    exact (H.trans (mul_le_mul_of_nonneg_left ih hD.le)).trans_eq (by rw [pow_succ]; ring)

private theorem angular_dyadic_majorization (m r : ℕ) (hm : 0<m) {K : ℝ → ℝ} {t : ℝ}
    (hK : K t≤(m:ℝ)) (hTail : t≠0 → K t≤(m:ℝ)*(π/((m:ℝ)*|t|))^(2*r))
    (k : ℕ) (hCover : |t|<(2:ℝ)^(k+1)/(m:ℝ)) :
    K t≤
      ∑ j ∈ Finset.range (k+1),
        (Ioc (-((2:ℝ)^(j+1)/(m:ℝ))) ((2:ℝ)^(j+1)/(m:ℝ))).indicator
          (fun _ => (m:ℝ)*π^(2*r)*(((2:ℝ)^(2*r))⁻¹)^j) t := by
  let M := (m:ℝ)
  let q := ((2:ℝ)^(2*r))⁻¹
  let A := π^(2*r)
  let f (j : ℕ) := (Ioc (-((2:ℝ)^(j+1)/M)) ((2:ℝ)^(j+1)/M)).indicator (fun _ => M*A*q^j) t
  have hM : 0<M := by dsimp only [M]; exact_mod_cast hm
  have hA : 1≤A := one_le_pow₀ (show (1:ℝ)≤π by linarith only [pi_gt_three])
  have hMem (j : ℕ) (hj : |t|<(2:ℝ)^(j+1)/M) : t∈Ioc (-((2:ℝ)^(j+1)/M)) ((2:ℝ)^(j+1)/M) := by
    exact ⟨(abs_lt.mp hj).1,(abs_lt.mp hj).2.le⟩
  have hLast (j : ℕ) (hj : |t|<(2:ℝ)^(j+1)/M) : f j=M*A*q^j :=
    Set.indicator_of_mem (hMem j hj) _
  have hPos (j : ℕ) : 0≤f j := Set.indicator_nonneg (fun _ _ => by
    dsimp only [A,q]
    positivity) t
  change K t≤∑ j ∈ Finset.range (k+1), f j
  change (|t|<(2:ℝ)^(k+1)/M) at hCover
  induction k with
  | zero =>
    rw [Finset.sum_range_one,hLast 0 hCover,pow_zero,mul_one]
    exact hK.trans (le_mul_of_one_le_right hM.le hA)
  | succ k ih =>
    by_cases h : |t|<(2:ℝ)^(k+1)/M
    · rw [Finset.sum_range_succ]
      exact (ih h).trans (le_add_of_nonneg_right (hPos (k+1)))
    have hT : (2:ℝ)^(k+1)≤M*|t| := by
      have H := (div_le_iff₀ hM).mp (le_of_not_gt h)
      rwa [mul_comm] at H
    have ht₀ : t≠0 := by intro hZ; rw [hZ,abs_zero,mul_zero] at hT; exact (not_le_of_gt (pow_pos (by norm_num : (0:ℝ)<2) _)) hT
    have hK' : K t≤M*(π/(M*|t|))^(2*r) := hTail ht₀
    rw [Finset.sum_range_succ,hLast (k+1) hCover]
    refine hK'.trans ?_
    have hC : M*(π/(M*|t|))^(2*r)≤M*(π/(2:ℝ)^(k+1))^(2*r) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left pi_pos.le (by positivity) hT) _) hM.le
    refine hC.trans ((show M*(π/(2:ℝ)^(k+1))^(2*r)=M*A*q^(k+1) by
      dsimp only [A,q]
      rw [div_pow,inv_pow,←pow_mul,←pow_mul,mul_comm (k+1) (2*r),div_eq_mul_inv,mul_assoc]
      ring).le.trans ?_)
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hPos j)

/-- The localized positive kernel integral after shifting a full period. -/
def appendixAngularKernelAverage (a b : ℝ) (m r : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (-π)..π, appendixAngularWeight a b (t-s)*(appendixFejerPowerPolynomial m r).eval (cos s)

theorem appendix_angular_kernel_average_period (a b : ℝ) (m r : ℕ) (t : ℝ) :
    appendixAngularKernelAverage a b m r t=
      ∫ u in (-π)..π, appendixAngularWeight a b u*(appendixFejerPowerPolynomial m r).eval (cos (t-u)) := by
  let g (u : ℝ) := appendixAngularWeight a b u*(appendixFejerPowerPolynomial m r).eval (cos (t-u))
  have hp : Function.Periodic g (2*π) := by
    intro u
    unfold g
    rw [appendix_angular_weight_periodic a b,show t-(u+2*π)=t-u-2*π by ring]
    rw [cos_sub_two_pi]
  have hShift := hp.intervalIntegral_add_eq (t-π) (-π)
  rw [show t-π+2*π=t+π by ring,show -π+2*π=π by ring] at hShift
  change (∫ s in (-π)..π, appendixAngularWeight a b (t-s)*(appendixFejerPowerPolynomial m r).eval (cos s))=_
  have h := intervalIntegral.integral_comp_sub_left (f := g) (a := -π) (b := π) t
  rw [sub_neg_eq_add,hShift] at h
  simpa only [g,sub_sub_cancel] using h

/-- The lower integral scale is realized on the central kernel window. -/
theorem appendix_angular_kernel_average_lower {a b : ℝ} (ha : -1<a) (hb : -1<b)
    (m r : ℕ) (hm : 0<m) (t : ℝ) :
    ((2/π)^2)^r*appendixAngularAverage a b m t≤appendixAngularKernelAverage a b m r t := by
  let M := (m:ℝ)
  let δ := 1/M
  let U := appendixAngularWeight a b
  let K (s : ℝ) := (appendixFejerPowerPolynomial m r).eval (cos s)
  have hM : 0<M := by dsimp only [M]; exact_mod_cast hm
  have hM₁ : 1≤M := by dsimp only [M]; exact_mod_cast hm
  have hδ : 0<δ := div_pos zero_lt_one hM
  have hπ : δ≤π := (div_le_one hM).mpr hM₁ |>.trans (by linarith only [pi_gt_three])
  have hI (l u : ℝ) : IntervalIntegrable (fun s => U (t-s)*K s) volume l u :=
    (angular_weight_integrable_reflected ha hb t l u).mul_continuousOn
      (((appendixFejerPowerPolynomial m r).continuous.comp continuous_cos).continuousOn)
  have hNon : 0≤ᵐ[volume.restrict (Ioc (-π) π)] fun s => U (t-s)*K s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hS : |s|≤π := abs_le.mpr ⟨hs.1.le,hs.2⟩
    exact mul_nonneg (appendix_angular_weight_nonneg a b _) (appendix_fejer_power_bounds m r hm hS).1
  let C := M*((2/π)^2)^r
  change ((2/π)^2)^r*(M*∫ u in t-δ..t+δ, U u)≤_
  calc
    _ = C*(∫ s in (-δ)..δ, U (t-s)) := by rw [angular_weight_window_reflected]; dsimp only [C]; ring
    _ ≤ ∫ s in (-δ)..δ, U (t-s)*K s := by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by linarith only [hδ]) 
        ((angular_weight_integrable_reflected ha hb t (-δ) δ).const_mul _) (hI (-δ) δ)
      intro s hs
      have hs' : |s|≤δ := abs_le.mpr hs
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left
        ((appendix_fejer_power_bounds m r hm (hs'.trans hπ)).2.2.1 hs')
        (appendix_angular_weight_nonneg a b _)
    _ ≤ _ := intervalIntegral.integral_mono_interval (neg_le_neg hπ)
      (by linarith only [hδ]) hπ hNon (hI (-π) π)

/-- Dyadic comparison for any continuous kernel with the indicated uniform and tail bounds. -/
theorem appendix_angular_power_tail_integral {a b : ℝ} (ha : -1<a) (hb : -1<b)
    (m r : ℕ) (hm : 0<m) {D : ℝ} (hD : 0<D)
    (hDoubling : ∀ t v : ℝ, 0<v →
      (∫ u in t-2*v..t+2*v, appendixAngularWeight a b u)≤
        D*(∫ u in t-v..t+v, appendixAngularWeight a b u))
    (hPower : D/(2:ℝ)^(2*r)≤1/2) (K : ℝ → ℝ) (hKcont : Continuous K)
    (hK : ∀ s : ℝ, |s|≤π → K s≤(m:ℝ) ∧ (s≠0 → K s≤(m:ℝ)*(π/((m:ℝ)*|s|))^(2*r))) (t : ℝ) :
    (∫ s in (-π)..π, appendixAngularWeight a b (t-s)*K s)≤
      (2*π^(2*r)*D)*appendixAngularAverage a b m t := by
  let M := (m:ℝ)
  let δ := 1/M
  let F (s : ℝ) := appendixAngularWeight a b (t-s)
  let J := ⌈π*M⌉₊
  let z := ((2:ℝ)^(2*r))⁻¹
  let A := π^(2*r)
  let R (j : ℕ) := (2:ℝ)^(j+1)/M
  let W (j : ℕ) (s : ℝ) := (Ioc (-R j) (R j)).indicator F s
  let q (j : ℕ) (s : ℝ) := M*A*z^j*W j s
  let I := ∫ u in t-δ..t+δ, appendixAngularWeight a b u
  have hM : 0<M := by dsimp only [M]; exact_mod_cast hm
  have hδ : 0<δ := by dsimp only [δ]; positivity
  have hJ : π<R J := by
    apply (lt_div_iff₀ hM).mpr
    refine (Nat.le_ceil _).trans_lt ?_
    exact_mod_cast (Nat.lt_succ_self J).trans (show J+1<2^(J+1) from Nat.lt_two_pow_self)
  have hRadius (j : ℕ) : 0<R j := div_pos (by positivity) hM
  have hNon (s : ℝ) : 0≤F s := appendix_angular_weight_nonneg a b _
  have hInt (l u : ℝ) : IntervalIntegrable F volume l u :=
    angular_weight_integrable_reflected ha hb t l u
  have hI : 0≤I := intervalIntegral.integral_nonneg (by linarith only [hδ])
    (fun u _ => appendix_angular_weight_nonneg a b u)
  have hKInt : IntervalIntegrable (fun s => F s*K s) volume (-π) π :=
    (hInt (-π) π).mul_continuousOn hKcont.continuousOn
  have hπ : -π≤π := by linarith only [pi_pos]
  have hQ (j : ℕ) : IntervalIntegrable (q j) volume (-π) π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hπ]
    exact ((hInt (-π) π).1.indicator measurableSet_Ioc).const_mul _
  have hSum : (∫ s in (-π)..π, F s*K s)≤∫ s in (-π)..π, ∑ j ∈ Finset.range (J+1), q j s := by
    have hSumInt : IntervalIntegrable (fun s => ∑ j ∈ Finset.range (J+1), q j s) volume (-π) π := by
      rw [show (fun s => ∑ j ∈ Finset.range (J+1), q j s)=∑ j ∈ Finset.range (J+1), q j by
        funext s
        rw [Finset.sum_apply]]
      exact IntervalIntegrable.sum (Finset.range (J+1)) (fun j _ => hQ j)
    apply intervalIntegral.integral_mono_on hπ hKInt hSumInt
    intro s hs
    have hS : |s|≤π := abs_le.mpr hs
    obtain ⟨hBase,hTail⟩ := hK s hS
    have h := angular_dyadic_majorization m r hm hBase hTail J (hS.trans_lt hJ)
    have H := mul_le_mul_of_nonneg_left h (hNon s)
    rw [Finset.mul_sum] at H
    refine H.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    change F s*(Ioc (-R j) (R j)).indicator (fun _ => M*A*z^j) s=M*A*z^j*W j s
    by_cases hMem : s∈Ioc (-R j) (R j)
    · rw [Set.indicator_of_mem hMem]
      unfold W
      rw [Set.indicator_of_mem hMem,mul_comm]
    · rw [Set.indicator_of_notMem hMem]
      unfold W
      rw [Set.indicator_of_notMem hMem,mul_zero,mul_zero]
  have hW (j : ℕ) : (∫ s in (-π)..π, W j s)≤D^(j+1)*I := by
    have hR := (hRadius j).le
    have hs : -R j≤R j := by linarith only [hR]
    calc
      _ ≤ ∫ s in (-R j)..R j, F s := by
        unfold W
        rw [intervalIntegral.integral_of_le hπ,intervalIntegral.integral_of_le hs,setIntegral_indicator measurableSet_Ioc]
        exact setIntegral_mono_set (hInt (-R j) (R j)).1 (Eventually.of_forall hNon) inter_subset_right.eventuallySubset
      _ ≤ _ := by
        rw [angular_weight_window_reflected]
        rw [show R j=(2:ℝ)^(j+1)*δ by dsimp only [R,δ]; ring]
        exact appendix_angular_window_dyadic hD hDoubling t hδ (j+1)
  have hMain (j : ℕ) : (∫ s in (-π)..π, q j s)≤(A*D*(M*I))*(1/2:ℝ)^j := by
    unfold q
    rw [intervalIntegral.integral_const_mul]
    have hC : 0≤M*A*z^j := by dsimp only [A,z]; positivity
    refine (mul_le_mul_of_nonneg_left (hW j) hC).trans ?_
    have hZ : 0≤D*z := by dsimp only [z]; positivity
    have he : D*z≤1/2 := by simpa only [z,div_eq_mul_inv] using hPower
    calc
      _ = (A*D*(M*I))*(D*z)^j := by rw [pow_succ,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ he j) (by dsimp only [A]; positivity)
  change (∫ s in (-π)..π, F s*K s)≤(2*A*D)*(M*I)
  calc
    _ ≤ ∫ s in (-π)..π, ∑ j ∈ Finset.range (J+1), q j s := hSum
    _ = ∑ j ∈ Finset.range (J+1), ∫ s in (-π)..π, q j s :=
      intervalIntegral.integral_finsetSum (fun j _ => hQ j)
    _ ≤ ∑ j ∈ Finset.range (J+1), (A*D*(M*I))*(1/2:ℝ)^j := Finset.sum_le_sum fun j _ => hMain j
    _ ≤ _ := by
      rw [←Finset.mul_sum,show 2*A*D*(M*I)=(A*D*(M*I))*2 by ring]
      exact mul_le_mul_of_nonneg_left (sum_geometric_two_le (J+1)) (by dsimp only [A]; positivity)

/-- A sufficiently high Fejér power controls every outer dyadic window. -/
theorem appendix_angular_kernel_average_upper {a b : ℝ} (ha : -1<a) (hb : -1<b)
    (m r : ℕ) (hm : 0<m) {D : ℝ} (hD : 0<D)
    (hDoubling : ∀ t v : ℝ, 0<v →
      (∫ u in t-2*v..t+2*v, appendixAngularWeight a b u)≤
        D*(∫ u in t-v..t+v, appendixAngularWeight a b u))
    (hPower : D/(2:ℝ)^(2*r)≤1/2) (t : ℝ) :
    appendixAngularKernelAverage a b m r t≤(2*π^(2*r)*D)*appendixAngularAverage a b m t :=
  appendix_angular_power_tail_integral ha hb m r hm hD hDoubling hPower _
    ((appendixFejerPowerPolynomial m r).continuous.comp continuous_cos)
    (fun _ hs => let H := appendix_fejer_power_bounds m r hm hs; ⟨H.2.1,H.2.2.2⟩) t

end
end PersymmetricExtremals
