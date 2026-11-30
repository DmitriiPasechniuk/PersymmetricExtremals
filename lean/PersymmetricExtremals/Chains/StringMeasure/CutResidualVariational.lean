import PersymmetricExtremals.Chains.StringMeasure.CutFunctional

namespace PersymmetricExtremals.Chains.StringMeasure

open Real Set MeasureTheory
open scoped InnerProductSpace

noncomputable section

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

/-- The residual defined by the inverse of `I + h K_θ`. -/
def bridgeResidual (h : ℝ) (p : UnitPoint) : BridgeL2 θ :=
  bridgeInverse θ h (bridgeCut θ p)

/-- The reproducing-kernel fit of the cut data. -/
def bridgeFit (h : ℝ) (p : UnitPoint) : bridgeSpace :=
  h • (bridgeSampling θ).adjoint (bridgeResidual θ h p)

/-- The strictly convex quadratic functional minimized in §4. -/
def bridgeRisk (h : ℝ) (p : UnitPoint) (f : bridgeSpace) : ℝ :=
  ‖bridgeCut θ p-bridgeSampling θ f‖^2+h⁻¹*‖f‖^2

theorem bridgeSampling_values (f : bridgeSpace) : bridgeSampling θ f =ᵐ[θ] fun s => f s := by
  have h : Continuous (fun s : UnitPoint => f s) := by
    simp only [bridgeSpace_apply]
    exact bridgeRepresenter_continuous.inner continuous_const
  have hh : MemLp (fun s : UnitPoint => f s) 2 θ := by
    refine MemLp.of_bound h.aestronglyMeasurable ‖f‖ (ae_of_all _ fun s => ?_)
    simpa only [bridgeSpace_apply,bridgeRepresenter_norm,one_mul] using
      (norm_inner_le_norm (𝕜 := ℝ) (bridgeRepresenter s) f)
  change hh.toLp (fun s : UnitPoint => f s) =ᵐ[θ] fun s => f s
  exact hh.coeFn_toLp

theorem bridgeRisk_integral (h : ℝ) (p : UnitPoint) (f : bridgeSpace) :
    bridgeRisk θ h p f = (∫ s, (bridgeTest p s-f s)^2 ∂θ)+h⁻¹*‖f‖^2 := by
  unfold bridgeRisk
  congr 1
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (bridgeCut θ p) (bridgeSampling θ f),
    (bridgeCut_memLp θ p).coeFn_toLp,bridgeSampling_values θ f] with s hs hcut hf
  change ⟪((bridgeCut θ p-bridgeSampling θ f : BridgeL2 θ) s),
    ((bridgeCut θ p-bridgeSampling θ f : BridgeL2 θ) s)⟫_ℝ = _
  rw [hs]
  change ⟪bridgeCut θ p s-bridgeSampling θ f s,bridgeCut θ p s-bridgeSampling θ f s⟫_ℝ = _
  rw [show bridgeCut θ p s=bridgeTest p s from hcut,hf]
  simp [pow_two]

theorem bridgeFit_residual {h : ℝ} (hh : 0≤h) (p : UnitPoint) :
    bridgeCut θ p-bridgeSampling θ (bridgeFit θ h p) = bridgeResidual θ h p := by
  have hInv := bridgeShift_inverse_apply θ hh (bridgeCut θ p)
  change bridgeResidual θ h p+h • bridgeIntegralOperator θ (bridgeResidual θ h p) = bridgeCut θ p at hInv
  have hSample : bridgeSampling θ (bridgeFit θ h p) =
      h • bridgeIntegralOperator θ (bridgeResidual θ h p) := by
    rw [bridgeFit,map_smul,bridgeIntegralOperator,ContinuousLinearMap.comp_apply]
  rw [hSample,← hInv]
  abel

theorem bridgeResidual_normal {h : ℝ} (hh : 0<h) (p : UnitPoint) (g : bridgeSpace) :
    ⟪bridgeResidual θ h p, bridgeSampling θ g⟫_ℝ = h⁻¹*⟪bridgeFit θ h p,g⟫_ℝ := by
  let v : bridgeSpace := (bridgeSampling θ).adjoint (bridgeResidual θ h p)
  have hs := real_inner_smul_left v g h
  rw [← ContinuousLinearMap.adjoint_inner_left,bridgeFit]
  change ⟪v,g⟫_ℝ = h⁻¹*⟪h • v,g⟫_ℝ
  rw [hs,← mul_assoc,inv_mul_cancel₀ hh.ne',one_mul]

theorem bridgeResidual_normal_integral {h : ℝ} (hh : 0<h) (p : UnitPoint) (g : bridgeSpace) :
    (∫ s, bridgeResidual θ h p s*g s ∂θ) = h⁻¹*⟪bridgeFit θ h p,g⟫_ℝ := by
  rw [← bridgeResidual_normal θ hh,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [bridgeSampling_values θ g] with s hs
  simp [hs,RCLike.inner_apply,mul_comm]

theorem bridgeRisk_expand {h : ℝ} (hh : 0<h) (p : UnitPoint) (g : bridgeSpace) :
    bridgeRisk θ h p (bridgeFit θ h p+g) = bridgeRisk θ h p (bridgeFit θ h p)+
      ‖bridgeSampling θ g‖^2+h⁻¹*‖g‖^2 := by
  have he : bridgeCut θ p-bridgeSampling θ (bridgeFit θ h p+g) =
      bridgeResidual θ h p-bridgeSampling θ g := by
    rw [map_add,sub_add_eq_sub_sub,bridgeFit_residual θ hh.le]
  simp only [bridgeRisk,he,bridgeFit_residual θ hh.le,norm_sub_sq_real,norm_add_sq_real]
  rw [bridgeResidual_normal θ hh]
  ring

theorem bridgeFit_risk {h : ℝ} (hh : 0<h) (p : UnitPoint) :
    bridgeRisk θ h p (bridgeFit θ h p) = ⟪bridgeCut θ p,bridgeResidual θ h p⟫_ℝ := by
  have he : bridgeCut θ p=bridgeResidual θ h p+bridgeSampling θ (bridgeFit θ h p) := by
    rw [← bridgeFit_residual θ hh.le p]
    abel
  calc
    _ = ‖bridgeResidual θ h p‖^2+h⁻¹*‖bridgeFit θ h p‖^2 := by
      rw [bridgeRisk,bridgeFit_residual θ hh.le]
    _ = ⟪bridgeResidual θ h p+bridgeSampling θ (bridgeFit θ h p),bridgeResidual θ h p⟫_ℝ := by
      rw [inner_add_left,real_inner_self_eq_norm_sq,
        real_inner_comm (bridgeResidual θ h p) (bridgeSampling θ (bridgeFit θ h p)),
        bridgeResidual_normal θ hh,real_inner_self_eq_norm_sq]
    _ = _ := by rw [he]

theorem bridgeFit_minimizes {h : ℝ} (hh : 0<h) (p : UnitPoint) :
    IsLeast (range (bridgeRisk θ h p)) ((bridgeDiagonal θ h p-1)/h) := by
  have hval : bridgeRisk θ h p (bridgeFit θ h p) = (bridgeDiagonal θ h p-1)/h := by
    rw [bridgeFit_risk θ hh,bridgeDiagonal,bridgeResidual]
    field_simp [hh.ne']
    ring
  refine ⟨⟨bridgeFit θ h p,hval⟩,?_⟩
  rintro v ⟨f,rfl⟩
  have he : f=bridgeFit θ h p+(f-bridgeFit θ h p) := by abel
  conv_rhs => rw [he]
  rw [bridgeRisk_expand θ hh,hval,add_assoc]
  exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr hh.le) (sq_nonneg _)))

theorem bridgeFit_minimizes_integral {h : ℝ} (hh : 0<h) (p : UnitPoint) :
    IsLeast (range (fun f : bridgeSpace => (∫ s, (bridgeTest p s-f s)^2 ∂θ)+h⁻¹*‖f‖^2))
      ((bridgeDiagonal θ h p-1)/h) := by
  have he : (fun f : bridgeSpace => (∫ s, (bridgeTest p s-f s)^2 ∂θ)+h⁻¹*‖f‖^2) = bridgeRisk θ h p :=
    funext fun f => (bridgeRisk_integral θ h p f).symm
  rw [he]
  exact bridgeFit_minimizes θ hh p

end
end PersymmetricExtremals.Chains.StringMeasure
