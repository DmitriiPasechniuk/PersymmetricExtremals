import PersymmetricExtremals.Chains.SineContinuum.LegendreFormBranchBounds

namespace PersymmetricExtremals.Chains.SineContinuum.LegendreForm

open Real Set Filter
open scoped Topology
noncomputable section

theorem leftIterated_hasDerivAt {s : ℝ} (hs : s ∈ Ioo (0:ℝ) π) (k : ℕ) (hk : k ≤ 2) :
    HasDerivAt (iteratedDeriv k leftMode) (iteratedDeriv (k+1) leftMode s) s := by
  have hs' : s ∈ Ico (0:ℝ) π := ⟨hs.1.le,hs.2⟩
  have hd := leftMode_derivatives_closed hs'
  have he : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases he with rfl | rfl | rfl
  · rw [iteratedDeriv_zero, hd.1]
    exact leftMode_hasDerivAt hs'
  · rw [hd.2.1]
    apply (leftFirst_hasDerivAt hs').congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    exact (leftMode_derivatives_closed ⟨(mem_Ioo.mp hx).1.le,(mem_Ioo.mp hx).2⟩).1
  · rw [hd.2.2]
    apply (leftSecond_hasDerivAt hs').congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    exact (leftMode_derivatives_closed ⟨(mem_Ioo.mp hx).1.le,(mem_Ioo.mp hx).2⟩).2.1

theorem rightIterated_hasDerivAt {s : ℝ} (hs : s ∈ Ioo (0:ℝ) π) (k : ℕ) (hk : k ≤ 2) :
    HasDerivAt (iteratedDeriv k rightMode) (iteratedDeriv (k+1) rightMode s) s := by
  have hr : π-s ∈ Ioo (0:ℝ) π := ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩
  have h := ((leftIterated_hasDerivAt hr k hk).comp s
    ((hasDerivAt_const s π).sub (hasDerivAt_id s))).const_mul ((-1:ℝ)^k)
  convert h using 1
  · funext x
    exact right_iteratedDeriv k x
  · rw [right_iteratedDeriv,pow_succ]
    simp only [zero_sub]
    ring

theorem leftKernelBranch_iterated_hasDerivAt (t : ℝ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) π)
    (k : ℕ) (hk : k ≤ 2) :
    HasDerivAt (iteratedDeriv k (leftKernelBranch t))
      (iteratedDeriv (k+1) (leftKernelBranch t) s) s := by
  rw [iteratedDeriv_leftKernelBranch]
  convert (leftIterated_hasDerivAt hs k hk).const_mul ((π/2)*rightMode t) using 1
  funext x
  exact iteratedDeriv_leftKernelBranch k x t

theorem rightKernelBranch_iterated_hasDerivAt (t : ℝ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) π)
    (k : ℕ) (hk : k ≤ 2) :
    HasDerivAt (iteratedDeriv k (rightKernelBranch t))
      (iteratedDeriv (k+1) (rightKernelBranch t) s) s := by
  rw [iteratedDeriv_rightKernelBranch]
  convert (rightIterated_hasDerivAt hs k hk).const_mul ((π/2)*leftMode t) using 1
  funext x
  exact iteratedDeriv_rightKernelBranch k x t

private theorem iteratedDeriv_two_sin_mul {f : ℝ → ℝ} {s : ℝ}
    (hf : ∀ᶠ x in 𝓝 s, HasDerivAt f (iteratedDeriv 1 f x) x)
    (hf' : HasDerivAt (iteratedDeriv 1 f) (iteratedDeriv 2 f s) s) :
    iteratedDeriv 2 (fun x => sin x * f x) s =
      -sin s*f s+2*cos s*iteratedDeriv 1 f s+sin s*iteratedDeriv 2 f s := by
  have he : deriv (fun x => sin x*f x) =ᶠ[𝓝 s]
      (fun x => cos x*f x+sin x*iteratedDeriv 1 f x) := by
    filter_upwards [hf] with x hx
    exact ((hasDerivAt_sin x).mul hx).deriv
  have hd := (((hasDerivAt_cos s).mul (hf.self_of_nhds)).add ((hasDerivAt_sin s).mul hf')).deriv
  change deriv (fun x => cos x*f x+sin x*iteratedDeriv 1 f x) s = _ at hd
  rw [show iteratedDeriv 2 (fun x => sin x*f x) s = deriv (deriv (fun x => sin x*f x)) s by
      simp only [iteratedDeriv_succ,iteratedDeriv_zero], he.deriv.eq_of_nhds, hd]
  ring

theorem leftKernelBranch_weightSecond (t : ℝ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) π) :
    iteratedDeriv 2 (fun x => sin x * leftKernelBranch t x) s =
      -sin s*leftKernelBranch t s + 2*cos s*iteratedDeriv 1 (leftKernelBranch t) s +
        sin s*iteratedDeriv 2 (leftKernelBranch t) s := by
  refine iteratedDeriv_two_sin_mul ?_ (leftKernelBranch_iterated_hasDerivAt t hs 1 (by norm_num))
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
  simpa only [iteratedDeriv_zero] using leftKernelBranch_iterated_hasDerivAt t hx 0 (by norm_num)

theorem rightKernelBranch_weightSecond (t : ℝ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) π) :
    iteratedDeriv 2 (fun x => sin x * rightKernelBranch t x) s =
      -sin s*rightKernelBranch t s + 2*cos s*iteratedDeriv 1 (rightKernelBranch t) s +
        sin s*iteratedDeriv 2 (rightKernelBranch t) s := by
  refine iteratedDeriv_two_sin_mul ?_ (rightKernelBranch_iterated_hasDerivAt t hs 1 (by norm_num))
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
  simpa only [iteratedDeriv_zero] using rightKernelBranch_iterated_hasDerivAt t hx 0 (by norm_num)

private theorem iteratedDeriv_two_sin_mul_iterate_sq {f : ℝ → ℝ} {s : ℝ}
    (hf : ∀ᶠ x in 𝓝 s, HasDerivAt (iteratedDeriv 1 f) (iteratedDeriv 2 f x) x)
    (hf' : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f s) s) :
    iteratedDeriv 2 (fun x => sin x * (iteratedDeriv 1 f x)^2) s =
      -sin s*(iteratedDeriv 1 f s)^2 +
        4*cos s*iteratedDeriv 1 f s*iteratedDeriv 2 f s +
        2*sin s*((iteratedDeriv 2 f s)^2+iteratedDeriv 1 f s*iteratedDeriv 3 f s) := by
  let u := iteratedDeriv 1 f
  let v := iteratedDeriv 2 f
  have h₂ : HasDerivAt u (v s) s := hf.self_of_nhds
  have he : deriv (fun x => sin x*(u x)^2) =ᶠ[𝓝 s]
      (fun x => cos x*(u x)^2+(2*sin x)*(u x*v x)) := by
    filter_upwards [hf] with x hx
    calc
      _ = _ := ((hasDerivAt_sin x).mul (hx.pow 2)).deriv
      _ = _ := by
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
        ring
  have hd := (((hasDerivAt_cos s).mul (h₂.pow 2)).add
    (((hasDerivAt_sin s).const_mul 2).mul (h₂.mul hf'))).deriv
  change deriv (fun x => cos x*(u x)^2+(2*sin x)*(u x*v x)) s = _ at hd
  change iteratedDeriv 2 (fun x => sin x*(u x)^2) s = _
  rw [show iteratedDeriv 2 (fun x => sin x*(u x)^2) s = deriv (deriv (fun x => sin x*(u x)^2)) s by
      simp only [iteratedDeriv_succ,iteratedDeriv_zero], he.deriv.eq_of_nhds, hd]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, Pi.mul_apply, u,v]
  ring

theorem leftKernelBranch_gradientWeightSecond (t : ℝ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) π) :
    let f := leftKernelBranch t
    iteratedDeriv 2 (fun x => sin x * (iteratedDeriv 1 f x)^2) s =
      -sin s*(iteratedDeriv 1 f s)^2 +
        4*cos s*iteratedDeriv 1 f s*iteratedDeriv 2 f s +
        2*sin s*((iteratedDeriv 2 f s)^2+iteratedDeriv 1 f s*iteratedDeriv 3 f s) := by
  refine iteratedDeriv_two_sin_mul_iterate_sq ?_ (leftKernelBranch_iterated_hasDerivAt t hs 2 (by norm_num))
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
  exact leftKernelBranch_iterated_hasDerivAt t hx 1 (by norm_num)

theorem rightKernelBranch_gradientWeightSecond (t : ℝ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) π) :
    let f := rightKernelBranch t
    iteratedDeriv 2 (fun x => sin x * (iteratedDeriv 1 f x)^2) s =
      -sin s*(iteratedDeriv 1 f s)^2 +
        4*cos s*iteratedDeriv 1 f s*iteratedDeriv 2 f s +
        2*sin s*((iteratedDeriv 2 f s)^2+iteratedDeriv 1 f s*iteratedDeriv 3 f s) := by
  refine iteratedDeriv_two_sin_mul_iterate_sq ?_ (rightKernelBranch_iterated_hasDerivAt t hs 2 (by norm_num))
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
  exact rightKernelBranch_iterated_hasDerivAt t hx 1 (by norm_num)

end
end PersymmetricExtremals.Chains.SineContinuum.LegendreForm
