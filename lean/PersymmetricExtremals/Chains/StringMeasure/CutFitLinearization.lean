import PersymmetricExtremals.Chains.StringMeasure.CutResidualVariational

namespace PersymmetricExtremals.Chains.StringMeasure

open Real Set MeasureTheory
open scoped InnerProductSpace ENNReal Ring

noncomputable section

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

/-- The covariance resolvent acts on the reproducing-kernel space. -/
def bridgeCovarianceShift (h : ℝ) : bridgeSpace →L[ℝ] bridgeSpace :=
  1+h • bridgeCovariance θ

private def bridgeCovarianceWoodbury (h : ℝ) : bridgeSpace →L[ℝ] bridgeSpace :=
  1-h • ((bridgeSampling θ).adjoint ∘L bridgeInverse θ h ∘L bridgeSampling θ)

private theorem bridgeCovarianceWoodbury_right {h : ℝ} (hh : 0≤h) (x : bridgeSpace) :
    bridgeCovarianceShift θ h (bridgeCovarianceWoodbury θ h x)=x := by
  let V := bridgeSampling θ
  let u := bridgeInverse θ h (V x)
  have hU := bridgeShift_inverse_apply θ hh (V x)
  change u+h • V (V.adjoint u)=V x at hU
  have hX : V (x-h • V.adjoint u)=u := by
    rw [map_sub,map_smul,← hU]
    abel
  change (x-h • V.adjoint u)+h • V.adjoint (V (x-h • V.adjoint u))=x
  rw [hX]
  abel

private theorem bridgeCovarianceWoodbury_left {h : ℝ} (hh : 0≤h) (x : bridgeSpace) :
    bridgeCovarianceWoodbury θ h (bridgeCovarianceShift θ h x)=x := by
  let V := bridgeSampling θ
  have hU := Ring.inverse_mul_cancel (bridgeShift θ h) (bridgeShift_isUnit θ hh)
  have hU := congrArg (fun T : BridgeL2 θ →L[ℝ] BridgeL2 θ => T (V x)) hU
  change bridgeInverse θ h (V x+h • V (V.adjoint (V x)))=V x at hU
  have hX : bridgeInverse θ h (V (x+h • V.adjoint (V x)))=V x := by
    rw [map_add,map_smul,hU]
  change (x+h • V.adjoint (V x))-
    h • V.adjoint (bridgeInverse θ h (V (x+h • V.adjoint (V x))))=x
  rw [hX]
  abel

private def bridgeCovarianceUnit {h : ℝ} (hh : 0≤h) : (bridgeSpace →L[ℝ] bridgeSpace)ˣ where
  val := bridgeCovarianceShift θ h
  inv := bridgeCovarianceWoodbury θ h
  val_inv := by
    apply ContinuousLinearMap.ext
    intro x
    change bridgeCovarianceShift θ h (bridgeCovarianceWoodbury θ h x)=x
    exact bridgeCovarianceWoodbury_right θ hh x
  inv_val := by
    apply ContinuousLinearMap.ext
    intro x
    change bridgeCovarianceWoodbury θ h (bridgeCovarianceShift θ h x)=x
    exact bridgeCovarianceWoodbury_left θ hh x

theorem bridgeCovarianceShift_isUnit {h : ℝ} (hh : 0≤h) : IsUnit (bridgeCovarianceShift θ h) :=
  ⟨bridgeCovarianceUnit θ hh,rfl⟩

def bridgeCovarianceInverse (h : ℝ) : bridgeSpace →L[ℝ] bridgeSpace := (bridgeCovarianceShift θ h)⁻¹ʳ

theorem bridgeCovarianceInverse_shift_apply {h : ℝ} (hh : 0≤h) (x : bridgeSpace) :
    bridgeCovarianceInverse θ h (bridgeCovarianceShift θ h x)=x := by
  have hI := Ring.inverse_mul_cancel (bridgeCovarianceShift θ h) (bridgeCovarianceShift_isUnit θ hh)
  exact congrArg (fun T : bridgeSpace →L[ℝ] bridgeSpace => T x) hI

theorem bridgeCovarianceShift_inverse_apply {h : ℝ} (hh : 0≤h) (x : bridgeSpace) :
    bridgeCovarianceShift θ h (bridgeCovarianceInverse θ h x)=x := by
  have hI := Ring.mul_inverse_cancel (bridgeCovarianceShift θ h) (bridgeCovarianceShift_isUnit θ hh)
  exact congrArg (fun T : bridgeSpace →L[ℝ] bridgeSpace => T x) hI

theorem bridgeCovarianceShift_quadratic (h : ℝ) (x : bridgeSpace) :
    ⟪bridgeCovarianceShift θ h x,x⟫_ℝ=‖x‖^2+h*‖bridgeSampling θ x‖^2 := by
  let V := bridgeSampling θ
  let y : bridgeSpace := V.adjoint (V x)
  change ⟪x+h • y,x⟫_ℝ=‖x‖^2+h*‖V x‖^2
  rw [inner_add_left,real_inner_smul_left y x h,real_inner_self_eq_norm_sq]
  change ‖x‖^2+h*⟪V.adjoint (V x),x⟫_ℝ=‖x‖^2+h*‖V x‖^2
  rw [ContinuousLinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq]

theorem bridgeCovarianceInverse_quadratic_bounds {h : ℝ} (hh : 0≤h) (y : bridgeSpace) :
    0≤⟪y,bridgeCovarianceInverse θ h y⟫_ℝ ∧ ⟪y,bridgeCovarianceInverse θ h y⟫_ℝ≤‖y‖^2 := by
  let x := bridgeCovarianceInverse θ h y
  have hEq : ⟪y,x⟫_ℝ=‖x‖^2+h*‖bridgeSampling θ x‖^2 := by
    rw [← bridgeCovarianceShift_quadratic,bridgeCovarianceShift_inverse_apply θ hh]
  have hLo : ‖x‖^2≤⟪y,x⟫_ℝ := by
    rw [hEq]
    exact le_add_of_nonneg_right (mul_nonneg hh (sq_nonneg _))
  have hHi := real_inner_le_norm y x
  have hNorm : ‖x‖≤‖y‖ := by
    by_contra! hlt
    have hp : 0<‖x‖ := (norm_nonneg y).trans_lt hlt
    have hh' := mul_lt_mul_of_pos_right hlt hp
    nlinarith only [hLo,hHi,hh']
  exact ⟨(sq_nonneg _).trans hLo,hHi.trans (by nlinarith only [mul_le_mul_of_nonneg_left hNorm (norm_nonneg y)])⟩

variable (θ₀ : Measure UnitPoint) [IsProbabilityMeasure θ₀]

/-- The cut residual of the reference fit, viewed pointwise on the interval. -/
def bridgeReferenceResidual (h : ℝ) (p s : UnitPoint) : ℝ := bridgeTest p s-bridgeFit θ₀ h p s

private def bridgeReferenceCut (h : ℝ) (p : UnitPoint) : BridgeL2 θ :=
  bridgeCut θ p-bridgeSampling θ (bridgeFit θ₀ h p)

/-- The functional-valued difference of the residual samples in §4. -/
def bridgeLinearResponse (h : ℝ) (p : UnitPoint) : bridgeSpace :=
  (bridgeSampling θ).adjoint (bridgeReferenceCut θ θ₀ h p)-
    (bridgeSampling θ₀).adjoint (bridgeResidual θ₀ h p)

private theorem bridgeReferenceCut_values (h : ℝ) (p : UnitPoint) :
    bridgeReferenceCut θ θ₀ h p =ᵐ[θ] bridgeReferenceResidual θ₀ h p := by
  filter_upwards [Lp.coeFn_sub (bridgeCut θ p) (bridgeSampling θ (bridgeFit θ₀ h p)),
    (bridgeCut_memLp θ p).coeFn_toLp,bridgeSampling_values θ (bridgeFit θ₀ h p)] with s hs hcut hf
  unfold bridgeReferenceCut bridgeReferenceResidual
  rw [hs]
  change bridgeCut θ p s-bridgeSampling θ (bridgeFit θ₀ h p) s=bridgeTest p s-bridgeFit θ₀ h p s
  rw [show bridgeCut θ p s=bridgeTest p s from hcut,hf]

theorem bridgeReferenceResidual_memLp (h : ℝ) (p : UnitPoint) :
    MemLp (bridgeReferenceResidual θ₀ h p) 2 θ :=
  (memLp_congr_ae (bridgeReferenceCut_values θ θ₀ h p)).mp (Lp.memLp (bridgeReferenceCut θ θ₀ h p))

theorem bridgeReferenceResidual_values {h : ℝ} (hh : 0≤h) (p : UnitPoint) :
    bridgeResidual θ₀ h p =ᵐ[θ₀] bridgeReferenceResidual θ₀ h p := by
  rw [← bridgeFit_residual θ₀ hh]
  exact bridgeReferenceCut_values θ₀ θ₀ h p

private theorem bridgeSampling_adjoint_integral (v : BridgeL2 θ) (r : UnitPoint → ℝ)
    (hv : v =ᵐ[θ] r) :
    (bridgeSampling θ).adjoint v=∫ s, r s • bridgeRepresenter s ∂θ := by
  have hLp : MemLp r 2 θ := (memLp_congr_ae hv).mp (Lp.memLp v)
  have hR := hLp.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hI : Integrable (fun s => r s • bridgeRepresenter s) θ :=
    hR.norm.mono' (hR.aestronglyMeasurable.smul bridgeRepresenter_continuous.aestronglyMeasurable)
      (ae_of_all _ fun s => by rw [norm_smul,bridgeRepresenter_norm,mul_one])
  apply ext_inner_right ℝ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,
    real_inner_comm f (∫ s, r s • bridgeRepresenter s ∂θ),← integral_inner hI]
  apply integral_congr_ae
  filter_upwards [hv,bridgeSampling_values θ f] with s hs hf
  change ⟪v s,bridgeSampling θ f s⟫_ℝ=⟪f,r s • bridgeRepresenter s⟫_ℝ
  rw [hs,hf,real_inner_comm (r s • bridgeRepresenter s) f,
    real_inner_smul_left (bridgeRepresenter s) f (r s),← bridgeSpace_apply f s]
  simp [RCLike.inner_apply,mul_comm]

theorem bridgeLinearResponse_integral {h : ℝ} (hh : 0≤h) (p : UnitPoint) :
    bridgeLinearResponse θ θ₀ h p=
      (∫ s, bridgeReferenceResidual θ₀ h p s • bridgeRepresenter s ∂θ)-
        ∫ s, bridgeReferenceResidual θ₀ h p s • bridgeRepresenter s ∂θ₀ := by
  unfold bridgeLinearResponse
  rw [bridgeSampling_adjoint_integral θ _ _ (bridgeReferenceCut_values θ θ₀ h p),
    bridgeSampling_adjoint_integral θ₀ _ _ (bridgeReferenceResidual_values θ₀ hh p)]

private theorem bridgeFit_displacement_shift {h : ℝ} (hh : 0≤h) (p : UnitPoint) :
    bridgeCovarianceShift θ h (bridgeFit θ h p-bridgeFit θ₀ h p)=h • bridgeLinearResponse θ θ₀ h p := by
  let V := bridgeSampling θ
  let V₀ := bridgeSampling θ₀
  let f := bridgeFit θ h p
  let f₀ := bridgeFit θ₀ h p
  let g := f-f₀
  let t := bridgeResidual θ h p
  let t₀ := bridgeResidual θ₀ h p
  have hT : bridgeReferenceCut θ θ₀ h p=t+V g := by
    unfold bridgeReferenceCut
    dsimp only [g,f,f₀,t,V]
    rw [map_sub,← bridgeFit_residual θ hh]
    abel
  change g+h • V.adjoint (V g)=h • (V.adjoint (bridgeReferenceCut θ θ₀ h p)-V₀.adjoint t₀)
  rw [hT,map_add,smul_sub,smul_add]
  have hg : g=h • V.adjoint t-h • V₀.adjoint t₀ := rfl
  rw [hg]
  abel

theorem bridgeFit_displacement {h : ℝ} (hh : 0≤h) (p : UnitPoint) :
    bridgeFit θ h p-bridgeFit θ₀ h p=h • bridgeCovarianceInverse θ h (bridgeLinearResponse θ θ₀ h p) := by
  have hs := bridgeFit_displacement_shift θ θ₀ hh p
  have h := congrArg (bridgeCovarianceInverse θ h) hs
  rw [bridgeCovarianceInverse_shift_apply θ hh,map_smul] at h
  exact h

private theorem bridgeRisk_expand_reference {h : ℝ} (hh : 0<h) (p : UnitPoint) (g : bridgeSpace) :
    bridgeRisk θ h p (bridgeFit θ₀ h p+g)=bridgeRisk θ h p (bridgeFit θ₀ h p)-
      2*⟪bridgeLinearResponse θ θ₀ h p,g⟫_ℝ+h⁻¹*⟪bridgeCovarianceShift θ h g,g⟫_ℝ := by
  let V := bridgeSampling θ
  let f₀ := bridgeFit θ₀ h p
  let t := bridgeReferenceCut θ θ₀ h p
  have he : bridgeCut θ p-V (f₀+g)=t-V g := by
    simp only [V,f₀,t,map_add,sub_add_eq_sub_sub,bridgeReferenceCut]
  have hφ : ⟪bridgeLinearResponse θ θ₀ h p,g⟫_ℝ=⟪t,V g⟫_ℝ-h⁻¹*⟪f₀,g⟫_ℝ := by
    rw [bridgeLinearResponse,inner_sub_left,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left,bridgeResidual_normal θ₀ hh]
  change ‖bridgeCut θ p-V (f₀+g)‖^2+h⁻¹*‖f₀+g‖^2=
    (‖t‖^2+h⁻¹*‖f₀‖^2)-2*⟪bridgeLinearResponse θ θ₀ h p,g⟫_ℝ+
      h⁻¹*⟪bridgeCovarianceShift θ h g,g⟫_ℝ
  rw [he,norm_sub_sq_real,norm_add_sq_real,hφ,bridgeCovarianceShift_quadratic]
  change ‖t‖^2-2*⟪t,V g⟫_ℝ+‖V g‖^2+h⁻¹*(‖f₀‖^2+2*⟪f₀,g⟫_ℝ+‖g‖^2)=_
  field_simp [hh.ne']
  ring

/-- Exact linearization of the cut diagonal, including the quadratic resolvent correction. -/
theorem bridgeDiagonal_linearization {h : ℝ} (hh : 0<h) (p : UnitPoint) :
    bridgeDiagonal θ h p-bridgeDiagonal θ₀ h p =
      h*((∫ s, (bridgeReferenceResidual θ₀ h p s)^2 ∂θ)-
        ∫ s, (bridgeReferenceResidual θ₀ h p s)^2 ∂θ₀)-
      h^2*⟪bridgeLinearResponse θ θ₀ h p,
        bridgeCovarianceInverse θ h (bridgeLinearResponse θ θ₀ h p)⟫_ℝ := by
  let f := bridgeFit θ h p
  let f₀ := bridgeFit θ₀ h p
  let g := f-f₀
  let φ := bridgeLinearResponse θ θ₀ h p
  have hS (ν : Measure UnitPoint) [IsProbabilityMeasure ν] :
      bridgeDiagonal ν h p=1+h*bridgeRisk ν h p (bridgeFit ν h p) := by
    rw [bridgeDiagonal,bridgeFit_risk ν hh,bridgeResidual]
  rw [hS θ,hS θ₀]
  have hE : f₀+g=f := by dsimp only [g]; abel
  have hExp := bridgeRisk_expand_reference θ θ₀ hh p g
  change bridgeRisk θ h p (f₀+g)=bridgeRisk θ h p f₀-2*⟪φ,g⟫_ℝ+
    h⁻¹*⟪bridgeCovarianceShift θ h g,g⟫_ℝ at hExp
  rw [hE,bridgeFit_displacement_shift θ θ₀ hh.le p] at hExp
  have hSimpl : h⁻¹*⟪h • φ,g⟫_ℝ=⟪φ,g⟫_ℝ := by
    rw [real_inner_smul_left φ g h,← mul_assoc,inv_mul_cancel₀ hh.ne',one_mul]
  rw [hSimpl] at hExp
  have hPair : ⟪φ,g⟫_ℝ=h*⟪φ,bridgeCovarianceInverse θ h φ⟫_ℝ := by
    dsimp only [g,f,f₀]
    rw [bridgeFit_displacement θ θ₀ hh.le p,
      real_inner_smul_right φ (bridgeCovarianceInverse θ h φ) h]
  rw [hPair] at hExp
  change (1+h*bridgeRisk θ h p f)-(1+h*bridgeRisk θ₀ h p f₀)=_
  rw [hExp,bridgeRisk_integral θ h p f₀,bridgeRisk_integral θ₀ h p f₀]
  unfold bridgeReferenceResidual
  ring

end
end PersymmetricExtremals.Chains.StringMeasure
