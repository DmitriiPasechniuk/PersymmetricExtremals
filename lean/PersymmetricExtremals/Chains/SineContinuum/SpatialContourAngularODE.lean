import PersymmetricExtremals.Chains.SineContinuum.LegendreFormModes

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology

noncomputable section

private def angularRootSin (t : ℝ) : ℝ := sqrt (sin t)

private theorem angularRootSin_deriv {t : ℝ} (ht : t∈Ioo (0:ℝ) π) :
    HasDerivAt angularRootSin (angularRootSin t*cos t/(2*sin t)) t := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have h : HasDerivAt angularRootSin _ t := (hasDerivAt_sin t).sqrt hs.ne'
  apply h.congr_deriv
  dsimp [angularRootSin]
  field_simp [hs.ne',(sqrt_pos.mpr hs).ne']
  rw [sq_sqrt hs.le]

private theorem angularRootSin_second {t : ℝ} (ht : t∈Ioo (0:ℝ) π) :
    HasDerivAt (deriv angularRootSin) (angularRootSin t*(-1/4-1/(4*sin t^2))) t := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have h := ((angularRootSin_deriv ht).mul (hasDerivAt_cos t)).div
    ((hasDerivAt_sin t).const_mul 2) (mul_ne_zero (by norm_num) hs.ne')
  have E : deriv angularRootSin =ᶠ[𝓝 t]
      (fun s => angularRootSin s*cos s/(2*sin s)) :=
    (show ∀ᶠ s in 𝓝 t, s∈Ioo 0 π from Ioo_mem_nhds ht.1 ht.2).mono
      (fun _ hs => (angularRootSin_deriv hs).deriv)
  apply (h.congr_of_eventuallyEq E).congr_deriv
  simp only [Pi.mul_apply]
  field_simp [hs.ne']
  linear_combination -(4:ℝ)*angularRootSin t*sin_sq_add_cos_sq t

private theorem angularMode_zero_ode {G G' : ℝ → ℝ}
    (hG : ∀ t∈Ioo (0:ℝ) π, HasDerivAt G (G' t) t)
    (hFlux : ∀ t∈Ioo (0:ℝ) π,
      HasDerivAt (fun s => sin s*G' s) ((1/4)*sin t*G t) t)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) π) :
    let Y (x : ℝ) := sqrt (sin x)*G x
    HasDerivAt (deriv Y) (-Y t/(4*sin t^2)) t := by
  intro Y
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hG₂ : HasDerivAt G' ((1/4)*G t-cos t/sin t*G' t) t := by
    have h := (hFlux t ht).div (hasDerivAt_sin t) hs.ne'
    have E : G' =ᶠ[𝓝 t] fun s => (sin s*G' s)/sin s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
      rw [mul_comm, mul_div_cancel_right₀ _ (sin_pos_of_pos_of_lt_pi hs'.1 hs'.2).ne']
    apply (h.congr_of_eventuallyEq E).congr_deriv
    field_simp [hs.ne']
  have h' {s : ℝ} (hs' : s∈Ioo (0:ℝ) π) :
      HasDerivAt Y ((angularRootSin s*cos s/(2*sin s))*G s+angularRootSin s*G' s) s :=
    (angularRootSin_deriv hs').mul (hG s hs')
  have hE : deriv Y =ᶠ[𝓝 t]
      (fun s => deriv angularRootSin s*G s+angularRootSin s*G' s) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
    rw [(h' hs').deriv,(angularRootSin_deriv hs').deriv]
  have h := ((angularRootSin_second ht).mul (hG t ht)).add ((angularRootSin_deriv ht).mul hG₂)
  apply (h.congr_of_eventuallyEq hE).congr_deriv
  rw [(angularRootSin_deriv ht).deriv]
  change _=-(angularRootSin t*G t)/(4*sin t^2)
  field_simp [hs.ne']
  ring

/-- The two real angular modes in §6.1 satisfy the printed zero-mode ODE. -/
theorem spatialContourZeroModes_real_equation {t : ℝ} (ht : t∈Ioo (0:ℝ) π) :
    let Y₁ (s : ℝ) := sqrt (sin s)*LegendreForm.leftMode s
    let Y₂ (s : ℝ) := sqrt (sin s)*LegendreForm.rightMode s
    HasDerivAt (deriv Y₁) (-Y₁ t/(4*sin t^2)) t ∧
    HasDerivAt (deriv Y₂) (-Y₂ t/(4*sin t^2)) t :=
  ⟨angularMode_zero_ode
      (fun _ hs => LegendreForm.leftMode_hasDerivAt ⟨hs.1.le,hs.2⟩)
      (fun _ hs => LegendreForm.left_flux_hasDerivAt hs) ht,
    angularMode_zero_ode
      (fun _ hs => LegendreForm.rightMode_hasDerivAt ⟨hs.1,hs.2.le⟩)
      (fun _ hs => LegendreForm.right_flux_hasDerivAt hs) ht⟩

end
end PersymmetricExtremals.Chains.SineContinuum
