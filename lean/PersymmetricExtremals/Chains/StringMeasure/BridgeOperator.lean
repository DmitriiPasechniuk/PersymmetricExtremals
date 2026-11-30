import PersymmetricExtremals.Chains.StringMeasure.BridgeSpace
import PersymmetricExtremals.Chains.Continuum.HilbertSchmidt

namespace PersymmetricExtremals.Chains.StringMeasure

open Set MeasureTheory Real Module Module.End InnerProductSpace
open scoped InnerProductSpace ENNReal

noncomputable section

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

abbrev BridgeL2 (θ : Measure UnitPoint) := Lp ℝ 2 θ

private def bridgeRaw (u : bridgeSpace) (s : UnitPoint) : ℝ := ⟪bridgeRepresenter s, u⟫_ℝ

private theorem bridgeRaw_continuous (u : bridgeSpace) : Continuous (bridgeRaw u) :=
  bridgeRepresenter_continuous.inner continuous_const

private theorem bridgeRaw_bound (u : bridgeSpace) (s : UnitPoint) : ‖bridgeRaw u s‖ ≤ ‖u‖ := by
  have h := norm_inner_le_norm (𝕜 := ℝ) (bridgeRepresenter s) u
  simpa only [bridgeRaw, bridgeRepresenter_norm, one_mul] using h

private theorem bridgeRaw_memLp (u : bridgeSpace) : MemLp (bridgeRaw u) 2 θ :=
  MemLp.of_bound (bridgeRaw_continuous u).aestronglyMeasurable ‖u‖
    (Filter.Eventually.of_forall (bridgeRaw_bound u))

private def bridgeSample (u : bridgeSpace) : BridgeL2 θ :=
  (bridgeRaw_memLp θ u).toLp (bridgeRaw u)

private theorem bridgeSample_ae (u : bridgeSpace) : bridgeSample θ u =ᵐ[θ] bridgeRaw u :=
  (bridgeRaw_memLp θ u).coeFn_toLp

private def bridgeSamplingLinear : bridgeSpace →ₗ[ℝ] BridgeL2 θ where
  toFun := bridgeSample θ
  map_add' u v := by
    apply Lp.ext
    filter_upwards [bridgeSample_ae θ (u+v), bridgeSample_ae θ u, bridgeSample_ae θ v,
      Lp.coeFn_add (bridgeSample θ u) (bridgeSample θ v)] with s hs hu hv ha
    rw [ha, hs]
    change bridgeRaw (u + v) s = bridgeSample θ u s + bridgeSample θ v s
    rw [hu, hv]
    exact inner_add_right _ _ _
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [bridgeSample_ae θ (c • u), bridgeSample_ae θ u,
      Lp.coeFn_smul c (bridgeSample θ u)] with s hs hu ha
    change bridgeSample θ (c • u) s = ((c • bridgeSample θ u) : BridgeL2 θ) s
    rw [ha, hs]
    change bridgeRaw (c • u) s = c * bridgeSample θ u s
    rw [hu]
    simp [bridgeRaw, real_inner_smul_right]

private theorem bridgeSample_bound (u : bridgeSpace) : ‖bridgeSample θ u‖ ≤ ‖u‖ := by
  have h := Lp.norm_le_of_ae_bound (f := bridgeSample θ u) (norm_nonneg u) (by
    filter_upwards [bridgeSample_ae θ u] with s hs
    rw [hs]
    exact bridgeRaw_bound u s)
  simpa [measureUnivNNReal, measure_univ] using h

/-- The bounded evaluation map from the reproducing-kernel space to L² of the measure. -/
def bridgeSampling : bridgeSpace →L[ℝ] BridgeL2 θ :=
  (bridgeSamplingLinear θ).mkContinuous 1 (fun u => by
    change ‖bridgeSample θ u‖ ≤ 1 * ‖u‖
    simpa only [one_mul] using bridgeSample_bound θ u)

private theorem bridgeSampling_ae (u : bridgeSpace) :
    bridgeSampling θ u =ᵐ[θ] bridgeRaw u := bridgeSample_ae θ u

def bridgeCovariance : bridgeSpace →L[ℝ] bridgeSpace :=
  (bridgeSampling θ).adjoint ∘L bridgeSampling θ

def bridgeIntegralOperator : BridgeL2 θ →L[ℝ] BridgeL2 θ :=
  bridgeSampling θ ∘L (bridgeSampling θ).adjoint

theorem bridgeIntegralOperator_ae (u : BridgeL2 θ) :
    bridgeIntegralOperator θ u =ᵐ[θ] fun s => ∫ t, bridgeKernel s t * u t ∂θ := by
  filter_upwards [bridgeSampling_ae θ ((bridgeSampling θ).adjoint u)] with s hs
  calc
    _ = bridgeRaw ((bridgeSampling θ).adjoint u) s := hs
    _ = ⟪bridgeSampling θ (bridgeRepresenter s), u⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [bridgeSampling_ae θ (bridgeRepresenter s)] with t ht
      rw [ht]
      have h : bridgeRaw (bridgeRepresenter s) t = bridgeKernel s t :=
        (real_inner_comm _ _).trans (bridgeRepresenter_inner s t)
      rw [h]
      simp [RCLike.inner_apply, mul_comm]


private theorem rankOne_integrable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ν : Measure UnitPoint) [IsFiniteMeasure ν]
    (k : UnitPoint → H) (hk : Continuous k) (hn : ∀ s, ‖k s‖ = 1) :
    Integrable (fun s => rankOne ℝ (k s) (k s)) ν := by
  have hcont : Continuous (fun s => rankOne ℝ (k s) (k s)) :=
    (((rankOne ℝ (E := H) (F := H)).continuous.comp hk).clm_apply hk)
  refine (integrable_const (μ := ν) (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun s => by rw [norm_rankOne, hn s, one_mul])

set_option maxHeartbeats 450000 in
theorem bridgeCovariance_eq_integral :
    bridgeCovariance θ = ∫ s, rankOne ℝ (bridgeRepresenter s) (bridgeRepresenter s) ∂θ := by
  have hI := rankOne_integrable θ bridgeRepresenter bridgeRepresenter_continuous bridgeRepresenter_norm
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [bridgeCovariance, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    L2.inner_def, ContinuousLinearMap.integral_apply hI v,
    ← integral_inner (hI.apply_continuousLinearMap v) u]
  apply integral_congr_ae
  filter_upwards [bridgeSampling_ae θ u, bridgeSampling_ae θ v] with s hu hv
  rw [hu, hv]
  simp [bridgeRaw, RCLike.inner_apply, real_inner_smul_right, real_inner_comm]

theorem bridgeCovariance_positive : (bridgeCovariance θ).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self _

theorem bridgeIntegralOperator_positive : (bridgeIntegralOperator θ).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint _

def bridgeGramEigenspaceEquiv {a : ℝ} (ha : a ≠ 0) :
    eigenspace (bridgeCovariance θ).toLinearMap a ≃ₗ[ℝ]
      eigenspace (bridgeIntegralOperator θ).toLinearMap a :=
  Continuum.gramEigenspaceEquiv (bridgeSampling θ).toLinearMap (bridgeSampling θ).adjoint.toLinearMap ha

instance bridgeAmbient_secondCountable : SecondCountableTopology BridgeAmbient := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

theorem bridgeSampling_hasSum_norm {ι : Type*} (b : HilbertBasis ι ℝ bridgeSpace) :
    HasSum (fun i => ‖bridgeSampling θ (b i)‖^2) 1 := by
  let : Countable ι := Continuum.orthonormal_countable b.orthonormal
  have hsum (s : UnitPoint) : HasSum (fun i => bridgeRaw (b i) s ^ 2) 1 := by
    simpa only [bridgeRaw, real_inner_comm (bridgeRepresenter s), bridgeRepresenter_norm, one_pow]
      using Continuum.basis_hasSum_sq b (bridgeRepresenter s)
  have hi := hasSum_integral_of_dominated_convergence
    (F := fun i s => bridgeRaw (b i) s ^ 2)
    (f := fun _ => (1:ℝ)) (μ := θ)
    (fun i s => bridgeRaw (b i) s ^ 2)
    (fun i => ((bridgeRaw_continuous (b i)).pow 2).aestronglyMeasurable)
    (fun i => Filter.Eventually.of_forall (fun _ => by rw [norm_pow, Real.norm_eq_abs, sq_abs]))
    (Filter.Eventually.of_forall (fun s => (hsum s).summable))
    (by
      have he : (fun s => ∑' i, bridgeRaw (b i) s ^ 2) = (fun _ => (1:ℝ)) :=
        funext fun s => (hsum s).tsum_eq
      rw [he]
      exact integrable_const _)
    (Filter.Eventually.of_forall hsum)
  have he (i : ι) : ‖bridgeSampling θ (b i)‖^2 = ∫ s, bridgeRaw (b i) s ^ 2 ∂θ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [bridgeSampling_ae θ (b i)] with s hs
    rw [hs]
    simp [pow_two]
  simpa only [← he, integral_const, probReal_univ, one_smul] using hi

theorem bridgeCovariance_hasSum_trace {ι : Type*} (b : HilbertBasis ι ℝ bridgeSpace) :
    HasSum (fun i => ⟪b i, bridgeCovariance θ (b i)⟫_ℝ) 1 := by
  simpa only [bridgeCovariance, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq] using bridgeSampling_hasSum_norm θ b

theorem bridgeIntegralOperator_hasSum_trace {ι : Type*} (b : HilbertBasis ι ℝ (BridgeL2 θ)) :
    HasSum (fun i => ⟪b i, bridgeIntegralOperator θ (b i)⟫_ℝ) 1 := by
  obtain ⟨κ, c, _⟩ := exists_hilbertBasis ℝ bridgeSpace
  exact Continuum.gram_hasSum_trace c b _ (bridgeSampling_hasSum_norm θ c)

theorem bridgeIntegralOperator_traceClass : Continuum.IsTraceClass (bridgeIntegralOperator θ) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ bridgeSpace
  exact (Continuum.gram_traceBound b _ (bridgeSampling_hasSum_norm θ b)).isTraceClass

theorem bridgeCovariance_traceClass : Continuum.IsTraceClass (bridgeCovariance θ) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ (BridgeL2 θ)
  have h := bridgeIntegralOperator_hasSum_trace θ b
  have he (i : ι) : ⟪b i, bridgeIntegralOperator θ (b i)⟫_ℝ =
      ‖(bridgeSampling θ).adjoint (b i)‖^2 := by
    rw [bridgeIntegralOperator, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  simp only [he] at h
  have h' := (Continuum.gram_traceBound b (bridgeSampling θ).adjoint h).isTraceClass
  simpa only [ContinuousLinearMap.adjoint_adjoint, bridgeCovariance] using h'

end
end PersymmetricExtremals.Chains.StringMeasure
