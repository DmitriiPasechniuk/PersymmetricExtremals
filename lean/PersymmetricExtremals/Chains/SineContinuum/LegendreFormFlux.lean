import PersymmetricExtremals.Chains.SineContinuum.LegendreFormProof

namespace PersymmetricExtremals.Chains.SineContinuum.LegendreForm

open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section

def leftKernelBranch (t s : ℝ) : ℝ := (π/2) * rightMode t * leftMode s

def rightKernelBranch (t s : ℝ) : ℝ := (π/2) * leftMode t * rightMode s

theorem kernel_left {s t : ℝ} (h : s ≤ t) : kernel s t = leftKernelBranch t s := by
  rw [kernel, min_eq_left h, max_eq_right h, leftKernelBranch]
  ring

theorem kernel_right {s t : ℝ} (h : t ≤ s) : kernel s t = rightKernelBranch t s := by
  rw [kernel, min_eq_right h, max_eq_left h, rightKernelBranch]

def leftKernelFlux (t s : ℝ) : ℝ := -sin s * ((π/2)*rightMode t*leftFirst s)

def rightKernelFlux (t s : ℝ) : ℝ := -sin s * ((π/2)*leftMode t*rightFirst s)

/-- The flux is evaluated by the left trace at its jump. Its cell-boundary
values are independent of the choice at the source, which is a grid node. -/
def kernelFlux (t s : ℝ) : ℝ :=
  if s ≤ t then leftKernelFlux t s else rightKernelFlux t s

def kernelGroundIntegrand (t s : ℝ) : ℝ := (1/4) * sin s * kernel s t

theorem kernelFlux_zero {t : ℝ} (ht : 0 < t) : kernelFlux t 0 = 0 := by
  simp [kernelFlux, ht.le, leftKernelFlux]

theorem kernelFlux_pi {t : ℝ} (ht : t < π) : kernelFlux t π = 0 := by
  simp [kernelFlux, not_le.mpr ht, rightKernelFlux]

theorem kernelFlux_jump {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) π) :
    rightKernelFlux t t - leftKernelFlux t t = 1 := by
  have h := (kernel_derivative_jump ht).2.2
  unfold rightKernelFlux leftKernelFlux
  linear_combination h

theorem hasDerivAt_leftKernelFlux {t s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) (hst : s ≤ t) :
    HasDerivAt (leftKernelFlux t) (-kernelGroundIntegrand t s) s := by
  have h := (left_flux_hasDerivAt hs).const_mul (-(π/2)*rightMode t)
  rw [kernelGroundIntegrand, kernel_left hst]
  convert h using 1
  · funext x
    unfold leftKernelFlux
    ring
  · unfold leftKernelBranch
    ring

theorem hasDerivAt_rightKernelFlux {t s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) (hst : t ≤ s) :
    HasDerivAt (rightKernelFlux t) (-kernelGroundIntegrand t s) s := by
  have h := (right_flux_hasDerivAt hs).const_mul (-(π/2)*leftMode t)
  rw [kernelGroundIntegrand, kernel_right hst]
  convert h using 1
  · funext x
    unfold rightKernelFlux
    ring
  · unfold rightKernelBranch
    ring

theorem hasDerivAt_kernelFlux {t s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) (hst : s ≠ t) :
    HasDerivAt (kernelFlux t) (-kernelGroundIntegrand t s) s := by
  rcases lt_or_gt_of_ne hst with h | h
  · apply (hasDerivAt_leftKernelFlux hs h.le).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with x hx
    exact ite_eq_left (mem_Iio.mp hx).le
  · apply (hasDerivAt_rightKernelFlux hs h.le).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact ite_eq_right (not_le.mpr (mem_Ioi.mp hx))

theorem kernelFlux_eq_neg_sin_deriv {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) π)
    (hs : s ∈ Icc (0 : ℝ) π) (hst : s ≠ t) :
    kernelFlux t s = -sin s * deriv (fun x => kernel x t) s := by
  rcases lt_or_gt_of_ne hst with h | h
  · have hd : HasDerivAt (leftKernelBranch t) ((π/2)*rightMode t*leftFirst s) s :=
      (leftMode_hasDerivAt ⟨hs.1, h.trans ht.2⟩).const_mul _
    have he : (fun x => kernel x t) =ᶠ[𝓝 s] leftKernelBranch t :=
      (show ∀ᶠ x in 𝓝 s, x ∈ Iio t from Iio_mem_nhds h).mono fun _ hx => kernel_left (mem_Iio.mp hx).le
    rw [kernelFlux, ite_eq_left h.le, (hd.congr_of_eventuallyEq he).deriv]
    rfl
  · have hd : HasDerivAt (rightKernelBranch t) ((π/2)*leftMode t*rightFirst s) s :=
      (rightMode_hasDerivAt ⟨ht.1.trans h, hs.2⟩).const_mul _
    have he : (fun x => kernel x t) =ᶠ[𝓝 s] rightKernelBranch t :=
      (show ∀ᶠ x in 𝓝 s, x ∈ Ioi t from Ioi_mem_nhds h).mono fun _ hx => kernel_right (mem_Ioi.mp hx).le
    rw [kernelFlux, ite_eq_right (not_le.mpr h), (hd.congr_of_eventuallyEq he).deriv]
    rfl

private theorem leftGroundIntegral {t a b : ℝ} (ht : t < π) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ t) :
    IntervalIntegrable (kernelGroundIntegrand t) volume a b ∧
      leftKernelFlux t b - leftKernelFlux t a + (∫ s in a..b, kernelGroundIntegrand t s) = 0 := by
  have hd : ContinuousOn (leftKernelFlux t) (Icc a b) := by
    apply continuous_sin.neg.continuousOn.mul (continuousOn_const.mul ?_)
    exact HasDerivAt.continuousOn fun s hs =>
      leftFirst_hasDerivAt ⟨ha.trans hs.1, (hs.2.trans hb).trans_lt ht⟩
  have hψ : ContinuousOn (fun s => kernel s t) (Icc a b) := by
    apply ContinuousOn.congr (f := leftKernelBranch t)
    · unfold leftKernelBranch
      exact continuousOn_const.mul (HasDerivAt.continuousOn fun s hs =>
        leftMode_hasDerivAt ⟨ha.trans hs.1, (hs.2.trans hb).trans_lt ht⟩)
    · exact fun s hs => kernel_left (hs.2.trans hb)
  have hi : IntervalIntegrable (kernelGroundIntegrand t) volume a b :=
    ((continuousOn_const.mul continuous_sin.continuousOn).mul hψ).intervalIntegrable_of_Icc hab
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hd
    (fun s hs => hasDerivAt_leftKernelFlux ⟨ha.trans_lt hs.1,(hs.2.trans_le hb).trans ht⟩
      (hs.2.le.trans hb)) hi.neg
  rw [intervalIntegral.integral_neg] at he
  exact ⟨hi, by linarith only [he]⟩

private theorem rightGroundIntegral {t a b : ℝ} (ht : 0 < t) (ha : t ≤ a)
    (hab : a ≤ b) (hb : b ≤ π) :
    IntervalIntegrable (kernelGroundIntegrand t) volume a b ∧
      rightKernelFlux t b - rightKernelFlux t a + (∫ s in a..b, kernelGroundIntegrand t s) = 0 := by
  have hd : ContinuousOn (rightKernelFlux t) (Icc a b) := by
    apply continuous_sin.neg.continuousOn.mul (continuousOn_const.mul ?_)
    exact HasDerivAt.continuousOn fun s hs =>
      rightFirst_hasDerivAt ⟨ht.trans_le (ha.trans hs.1), hs.2.trans hb⟩
  have hψ : ContinuousOn (fun s => kernel s t) (Icc a b) := by
    apply ContinuousOn.congr (f := rightKernelBranch t)
    · unfold rightKernelBranch
      exact continuousOn_const.mul (HasDerivAt.continuousOn fun s hs =>
        rightMode_hasDerivAt ⟨ht.trans_le (ha.trans hs.1), hs.2.trans hb⟩)
    · exact fun s hs => kernel_right (ha.trans hs.1)
  have hi : IntervalIntegrable (kernelGroundIntegrand t) volume a b :=
    ((continuousOn_const.mul continuous_sin.continuousOn).mul hψ).intervalIntegrable_of_Icc hab
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hd
    (fun s hs => hasDerivAt_rightKernelFlux ⟨(ht.trans_le ha).trans hs.1,hs.2.trans_le hb⟩
      (ha.trans hs.1.le)) hi.neg
  rw [intervalIntegral.integral_neg] at he
  exact ⟨hi, by linarith only [he]⟩

theorem kernelFlux_balance {t a b : ℝ} (ht : t ∈ Ioo (0 : ℝ) π) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ π) (hat : a ≠ t) (hbt : b ≠ t) :
    IntervalIntegrable (kernelGroundIntegrand t) volume a b ∧
      kernelFlux t b - kernelFlux t a + (∫ s in a..b, kernelGroundIntegrand t s) =
        if a < t ∧ t < b then 1 else 0 := by
  by_cases h : b < t
  · obtain ⟨hi, he⟩ := leftGroundIntegral ht.2 ha hab h.le
    exact ⟨hi, by simpa [kernelFlux, hab.trans h.le, h.le, not_lt.mpr h.le] using he⟩
  · have htb : t < b := lt_of_le_of_ne (le_of_not_gt h) hbt.symm
    rcases lt_or_gt_of_ne hat with h | h
    · obtain ⟨hl, el⟩ := leftGroundIntegral ht.2 ha h.le le_rfl
      obtain ⟨hr, er⟩ := rightGroundIntegral ht.1 le_rfl htb.le hb
      refine ⟨hl.trans hr, ?_⟩
      rw [kernelFlux, ite_eq_right (not_le.mpr htb), kernelFlux, ite_eq_left h.le,
        ite_eq_left ⟨h, htb⟩, ← intervalIntegral.integral_add_adjacent_intervals hl hr]
      linarith only [el, er, kernelFlux_jump ht]
    · obtain ⟨hi, he⟩ := rightGroundIntegral ht.1 h.le hab hb
      exact ⟨hi, by simpa [kernelFlux, not_le.mpr h, not_le.mpr htb, not_lt.mpr h.le] using he⟩

end
end PersymmetricExtremals.Chains.SineContinuum.LegendreForm
