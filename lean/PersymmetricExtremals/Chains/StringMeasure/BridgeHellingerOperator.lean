import PersymmetricExtremals.Chains.StringMeasure.BridgeHellinger
import PersymmetricExtremals.Chains.StringMeasure.CutFitLinearization

namespace PersymmetricExtremals.Chains.StringMeasure

open Real Set MeasureTheory
open scoped InnerProductSpace ENNReal

noncomputable section

private theorem bridgeLp_norm_sq_integral {μ : Measure UnitPoint} (u : BridgeL2 μ)
    (r : UnitPoint → ℝ) (hr : u =ᵐ[μ] r) : ‖u‖^2=∫ s, (r s)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hr] with s hs
  simp [hs,pow_two]

private theorem bridgeSpace_values_continuous (g : bridgeSpace) : Continuous (fun s : UnitPoint => g s) := by
  simp only [bridgeSpace_apply]
  exact bridgeRepresenter_continuous.inner continuous_const

private theorem bridgeSpace_value_norm (g : bridgeSpace) (s : UnitPoint) : ‖g s‖≤‖g‖ := by
  simpa only [bridgeSpace_apply,bridgeRepresenter_norm,one_mul] using
    (norm_inner_le_norm (𝕜 := ℝ) (bridgeRepresenter s) g)

variable (θ μ : Measure UnitPoint) [IsProbabilityMeasure θ] [IsFiniteMeasure μ]

omit [IsProbabilityMeasure θ] in
private theorem bridgeRootSample_memLp (hle : θ≤μ) (g : bridgeSpace) :
    MemLp (fun s : UnitPoint => bridgeRootDensity θ μ s*g s) 2 μ := by
  refine MemLp.of_bound ((bridgeRootDensity_measurable θ μ).mul
    (bridgeSpace_values_continuous g).measurable).aestronglyMeasurable ‖g‖ ?_
  filter_upwards [bridgeRootDensity_ae_le_one θ μ hle] with s hs
  have hρ : 0≤bridgeRootDensity θ μ s := sqrt_nonneg _
  rw [norm_mul,Real.norm_of_nonneg hρ]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (bridgeSpace_value_norm g s)

private def bridgeRootSample (hle : θ≤μ) (g : bridgeSpace) : BridgeL2 μ :=
  (bridgeRootSample_memLp θ μ hle g).toLp (fun s => bridgeRootDensity θ μ s*g s)

omit [IsProbabilityMeasure θ] in
private theorem bridgeRootSample_ae (hle : θ≤μ) (g : bridgeSpace) :
    bridgeRootSample θ μ hle g =ᵐ[μ] fun s => bridgeRootDensity θ μ s*g s :=
  (bridgeRootSample_memLp θ μ hle g).coeFn_toLp

private theorem bridgeRootSample_norm (hle : θ≤μ) (g : bridgeSpace) :
    ‖bridgeRootSample θ μ hle g‖=‖bridgeSampling θ g‖ := by
  have he : ‖bridgeRootSample θ μ hle g‖^2=‖bridgeSampling θ g‖^2 := by
    rw [bridgeLp_norm_sq_integral _ _ (bridgeRootSample_ae θ μ hle g),
      bridgeLp_norm_sq_integral _ _ (bridgeSampling_values θ g)]
    calc
      _ = ∫ s, (θ.rnDeriv μ s).toReal*(g s)^2 ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun s => by
          change (bridgeRootDensity θ μ s*g s)^2 = (θ.rnDeriv μ s).toReal*g s^2
          rw [mul_pow,bridgeRootDensity_sq]
      _ = _ := integral_toReal_rnDeriv_mul hle.absolutelyContinuous
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.ge)

private def bridgeRootSamplingLinear (hle : θ≤μ) : bridgeSpace →ₗ[ℝ] BridgeL2 μ where
  toFun := bridgeRootSample θ μ hle
  map_add' g f := by
    apply Lp.ext
    filter_upwards [bridgeRootSample_ae θ μ hle (g+f),bridgeRootSample_ae θ μ hle g,
      bridgeRootSample_ae θ μ hle f,Lp.coeFn_add (bridgeRootSample θ μ hle g) (bridgeRootSample θ μ hle f)]
      with s hgf hg hf hs
    rw [hs,hgf]
    change bridgeRootDensity θ μ s*(g+f) s=bridgeRootSample θ μ hle g s+bridgeRootSample θ μ hle f s
    rw [hg,hf]
    simp [bridgeSpace_apply,inner_add_right,mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [bridgeRootSample_ae θ μ hle (c • g),bridgeRootSample_ae θ μ hle g,
      Lp.coeFn_smul c (bridgeRootSample θ μ hle g)] with s hcg hg hs
    rw [hcg]
    change bridgeRootDensity θ μ s*(c • g) s=((c • bridgeRootSample θ μ hle g : BridgeL2 μ)) s
    rw [hs]
    change bridgeRootDensity θ μ s*(c • g) s=c*bridgeRootSample θ μ hle g s
    rw [hg]
    simp only [bridgeSpace_apply]
    rw [real_inner_smul_right (bridgeRepresenter s) g c]
    ring

/-- Multiplication by the square root of the density, applied to the RKHS values. -/
def bridgeRootSampling (hle : θ≤μ) : bridgeSpace →L[ℝ] BridgeL2 μ :=
  (bridgeRootSamplingLinear θ μ hle).mkContinuous ‖bridgeSampling θ‖ fun g => by
    change ‖bridgeRootSample θ μ hle g‖≤‖bridgeSampling θ‖*‖g‖
    rw [bridgeRootSample_norm θ μ hle g]
    exact (bridgeSampling θ).le_opNorm g

theorem bridgeRootSampling_values (hle : θ≤μ) (g : bridgeSpace) :
    bridgeRootSampling θ μ hle g =ᵐ[μ] fun s => bridgeRootDensity θ μ s*g s :=
  bridgeRootSample_ae θ μ hle g

theorem bridgeRootSampling_opNorm (hle : θ≤μ) : ‖bridgeRootSampling θ μ hle‖=‖bridgeSampling θ‖ := by
  apply le_antisymm
  · exact (bridgeRootSamplingLinear θ μ hle).mkContinuous_norm_le (C := ‖bridgeSampling θ‖)
      (norm_nonneg (bridgeSampling θ))
      (fun g => by
        show ‖bridgeRootSample θ μ hle g‖≤‖bridgeSampling θ‖*‖g‖
        rw [bridgeRootSample_norm θ μ hle g]
        exact (bridgeSampling θ).le_opNorm g)
  · apply ContinuousLinearMap.opNorm_le_bound (bridgeSampling θ) (norm_nonneg (bridgeRootSampling θ μ hle))
    intro g
    have h : ‖bridgeRootSampling θ μ hle g‖=‖bridgeSampling θ g‖ := bridgeRootSample_norm θ μ hle g
    rw [← h]
    exact (bridgeRootSampling θ μ hle).le_opNorm g

theorem bridgeSampling_opNorm_sq : ‖bridgeSampling θ‖^2=‖bridgeIntegralOperator θ‖ := by
  have h := ContinuousLinearMap.norm_adjoint_comp_self (bridgeSampling θ).adjoint
  rw [ContinuousLinearMap.adjoint_adjoint,LinearIsometryEquiv.norm_map] at h
  simpa only [bridgeIntegralOperator,pow_two] using h.symm

variable (θ₀ : Measure UnitPoint) [IsProbabilityMeasure θ₀]

/-- The coefficient of the Hellinger correction. -/
def bridgeHellingerConstant : ℝ := (‖bridgeSampling θ‖+‖bridgeSampling θ₀‖)^2

private theorem bridgeReferenceResidual_inner_integral (h : ℝ) (p : UnitPoint) (g : bridgeSpace) :
    ⟪∫ s, bridgeReferenceResidual θ₀ h p s • bridgeRepresenter s ∂θ,g⟫_ℝ =
      ∫ s, bridgeReferenceResidual θ₀ h p s*g s ∂θ := by
  let t := bridgeReferenceResidual θ₀ h p
  have hT := (bridgeReferenceResidual_memLp θ θ₀ h p).integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hI : Integrable (fun s => t s • bridgeRepresenter s) θ :=
    hT.norm.mono' (hT.aestronglyMeasurable.smul bridgeRepresenter_continuous.aestronglyMeasurable)
      (ae_of_all _ fun s => by rw [norm_smul,bridgeRepresenter_norm,mul_one])
  rw [real_inner_comm g (∫ s, t s • bridgeRepresenter s ∂θ),← integral_inner hI]
  apply integral_congr_ae
  exact ae_of_all _ fun s => by
    change ⟪g,t s • bridgeRepresenter s⟫_ℝ=t s*g s
    rw [real_inner_smul_right g (bridgeRepresenter s) (t s),real_inner_comm (bridgeRepresenter s) g,
      ← bridgeSpace_apply g s]

private theorem bridgeReferenceResidual_product_integrable (h : ℝ) (p : UnitPoint) (g : bridgeSpace) :
    Integrable (fun s => bridgeReferenceResidual θ₀ h p s*g s) θ := by
  have hT := (bridgeReferenceResidual_memLp θ θ₀ h p).integrable (by norm_num : (1:ℝ≥0∞)≤2)
  refine (hT.norm.mul_const ‖g‖).mono'
    (hT.aestronglyMeasurable.mul (bridgeSpace_values_continuous g).aestronglyMeasurable) (ae_of_all _ fun s => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (bridgeSpace_value_norm g s) (norm_nonneg _)

/-- The Hellinger estimate for the response of the cut diagonal. -/
theorem bridgeLinearResponse_hellinger {h : ℝ} (hh : 0≤h) (p : UnitPoint) :
    ‖bridgeLinearResponse θ θ₀ h p‖^2≤bridgeHellingerConstant θ θ₀*
      ∫ s, (bridgeReferenceResidual θ₀ h p s)^2 ∂(bridgeHellinger θ θ₀) := by
  let μ := θ+θ₀
  let ρ := bridgeRootDensity θ μ
  let ρ₀ := bridgeRootDensity θ₀ μ
  let t := bridgeReferenceResidual θ₀ h p
  let f := bridgeLinearResponse θ θ₀ h p
  have hle : θ≤μ := Measure.le_add_right le_rfl
  have hle₀ : θ₀≤μ := Measure.le_add_left le_rfl
  let Y := bridgeRootSampling θ μ hle
  let Y₀ := bridgeRootSampling θ₀ μ hle₀
  have hT : MemLp t 2 μ := by
    have hT₁ := bridgeReferenceResidual_memLp θ θ₀ h p
    have hT₀ := bridgeReferenceResidual_memLp θ₀ θ₀ h p
    exact (memLp_two_iff_integrable_sq (hT₁.aestronglyMeasurable.add_measure hT₀.aestronglyMeasurable)).2
      (hT₁.integrable_sq.add_measure hT₀.integrable_sq)
  have hU : MemLp (fun s => (ρ s-ρ₀ s)*t s) 2 μ := by
    refine hT.of_le_mul (c := 1)
      (((bridgeRootDensity_measurable θ μ).sub (bridgeRootDensity_measurable θ₀ μ)).aestronglyMeasurable.mul
        hT.aestronglyMeasurable) ?_
    filter_upwards [bridgeRootDensity_ae_le_one θ μ hle,bridgeRootDensity_ae_le_one θ₀ μ hle₀] with s hS hS₀
    have hR : 0≤ρ s := sqrt_nonneg _
    have hR₀ : 0≤ρ₀ s := sqrt_nonneg _
    have hB : ‖ρ s-ρ₀ s‖≤1 := by
      rw [Real.norm_eq_abs,abs_le]
      change ρ s≤1 at hS
      change ρ₀ s≤1 at hS₀
      constructor <;> linarith
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  let u := hU.toLp (fun s => (ρ s-ρ₀ s)*t s)
  have hu : u =ᵐ[μ] fun s => (ρ s-ρ₀ s)*t s := hU.coeFn_toLp
  have hH : ‖u‖^2=∫ s, (t s)^2 ∂(bridgeHellinger θ θ₀) := by
    rw [bridgeLp_norm_sq_integral _ _ hu]
    change _=∫ s, (t s)^2 ∂(μ.withDensity (fun s => ENNReal.ofReal ((ρ s-ρ₀ s)^2)))
    have hm : Measurable (fun s => ENNReal.ofReal ((ρ s-ρ₀ s)^2)) :=
      (((bridgeRootDensity_measurable θ μ).sub (bridgeRootDensity_measurable θ₀ μ)).pow_const 2).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      simp only [ENNReal.toReal_ofReal (sq_nonneg (ρ s-ρ₀ s)),smul_eq_mul,mul_pow]
  have hPair (g : bridgeSpace) : ⟪f,g⟫_ℝ=⟪u,Y g+Y₀ g⟫_ℝ := by
    unfold f
    rw [bridgeLinearResponse_integral θ θ₀ hh,inner_sub_left,
      bridgeReferenceResidual_inner_integral θ θ₀,bridgeReferenceResidual_inner_integral θ₀ θ₀]
    have hI := (integrable_toReal_rnDeriv_mul_iff hle.absolutelyContinuous).2
      (bridgeReferenceResidual_product_integrable θ θ₀ h p g)
    have hI₀ := (integrable_toReal_rnDeriv_mul_iff hle₀.absolutelyContinuous).2
      (bridgeReferenceResidual_product_integrable θ₀ θ₀ h p g)
    rw [← integral_toReal_rnDeriv_mul hle.absolutelyContinuous,
      ← integral_toReal_rnDeriv_mul hle₀.absolutelyContinuous,← integral_sub hI hI₀,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu,bridgeRootSampling_values θ μ hle g,bridgeRootSampling_values θ₀ μ hle₀ g,
      Lp.coeFn_add (Y g) (Y₀ g)] with s hs hY hY₀ hsum
    rw [hsum,hs]
    change (θ.rnDeriv μ s).toReal*(t s*g s)-(θ₀.rnDeriv μ s).toReal*(t s*g s)=
      ⟪(ρ s-ρ₀ s)*t s,Y g s+Y₀ g s⟫_ℝ
    rw [show Y g s=ρ s*g s from hY,show Y₀ g s=ρ₀ s*g s from hY₀,
      ← bridgeRootDensity_sq θ μ s,← bridgeRootDensity_sq θ₀ μ s]
    simp only [Real.inner_apply]
    dsimp only [ρ,ρ₀]
    ring
  have hB (g : bridgeSpace) : ⟪f,g⟫_ℝ≤
      ‖u‖*((‖bridgeSampling θ‖+‖bridgeSampling θ₀‖)*‖g‖) := by
    rw [hPair]
    have hN : ‖Y g+Y₀ g‖≤(‖bridgeSampling θ‖+‖bridgeSampling θ₀‖)*‖g‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [add_mul,← bridgeRootSampling_opNorm θ μ hle,← bridgeRootSampling_opNorm θ₀ μ hle₀]
      exact add_le_add (Y.le_opNorm g) (Y₀.le_opNorm g)
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hN (norm_nonneg _))
  have hf : ‖f‖≤‖u‖*(‖bridgeSampling θ‖+‖bridgeSampling θ₀‖) := by
    by_cases hzero : f=0
    · rw [hzero,norm_zero]
      positivity
    · have hb := hB f
      rw [real_inner_self_eq_norm_sq,pow_two,← mul_assoc] at hb
      by_contra! hf
      exact (not_lt_of_ge hb) (mul_lt_mul_of_pos_right hf (norm_pos_iff.mpr hzero))
  have hSq := pow_le_pow_left₀ (norm_nonneg f) hf 2
  rw [mul_pow,hH] at hSq
  exact hSq.trans_eq (mul_comm _ _)

theorem bridgeDiagonal_hellinger_lower {h : ℝ} (hh : 0<h) (p : UnitPoint) :
    h*((∫ s, (bridgeReferenceResidual θ₀ h p s)^2 ∂θ)-
      ∫ s, (bridgeReferenceResidual θ₀ h p s)^2 ∂θ₀)-h^2*bridgeHellingerConstant θ θ₀*
      (∫ s, (bridgeReferenceResidual θ₀ h p s)^2 ∂(bridgeHellinger θ θ₀))≤
      bridgeDiagonal θ h p-bridgeDiagonal θ₀ h p := by
  rw [bridgeDiagonal_linearization θ θ₀ hh]
  have hb := ((bridgeCovarianceInverse_quadratic_bounds θ hh.le (bridgeLinearResponse θ θ₀ h p)).2).trans
    (bridgeLinearResponse_hellinger θ θ₀ hh.le p)
  rw [mul_assoc (h^2)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hb (sq_nonneg h)) _

end
end PersymmetricExtremals.Chains.StringMeasure
