import PersymmetricExtremals.Chains.SineContinuum.SineHilbertBasis
import PersymmetricExtremals.Chains.SineContinuum.GreenEigenfunctions
import PersymmetricExtremals.Chains.Continuum.DiagonalOperator
import PersymmetricExtremals.Chains.Continuum.ReferenceSpectrum

/-! The spectral expansion of the Green kernel is an equality for the integral operator, with convergence in
operator norm.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real MeasureTheory
attribute [local instance] Measure.Subtype.measureSpace
set_option backward.isDefEq.respectTransparency true

/-- The Green kernel as a continuous function on the closed square.
-/
def greenContinuousKernel : C(LegendreInterval × LegendreInterval,ℝ) :=
  ⟨fun z => green z.1 z.2,by
    have hc : Continuous (fun z : LegendreInterval × LegendreInterval => ((z.1:ℝ),(z.2:ℝ))) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    exact green_continuousOn.comp_continuous
      (f := fun z : LegendreInterval × LegendreInterval => ((z.1:ℝ),(z.2:ℝ))) hc
      (fun z => ⟨z.1.property,z.2.property⟩)⟩

/-- The row `G(t, ·)` of the Green kernel, as an element of `L²(0,1)`.
-/
def greenRow (t : LegendreInterval) : LegendreSpace :=
  ContinuousMap.toLp 2 volume ℝ (greenContinuousKernel.curry t)

/-- Continuity: `Continuous greenRow`. -/
theorem greenRow_continuous : Continuous greenRow :=
  (ContinuousMap.toLp 2 volume ℝ).continuous.comp greenContinuousKernel.curry.continuous

/-- A uniform bound for the `L²` norms of the rows of the Green kernel.
-/
def greenRowBound : ℝ := ‖ContinuousMap.toLp (E := ℝ) 2 (volume : Measure LegendreInterval) ℝ‖*
  ‖greenContinuousKernel.curry‖

/-- The bound `‖greenRow t‖ ≤ greenRowBound`. -/
theorem greenRow_norm (t : LegendreInterval) : ‖greenRow t‖ ≤ greenRowBound :=
  ((ContinuousMap.toLp 2 volume ℝ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (greenContinuousKernel.curry.norm_coe_le_norm t) (norm_nonneg _))
/-- The continuous function `t ↦ ⟪G(t, ·), f⟫`.
-/
def greenEvaluation (f : LegendreSpace) : C(LegendreInterval,ℝ) :=
  ⟨fun t => inner ℝ (greenRow t) f,greenRow_continuous.inner continuous_const⟩

/-- The linear map `f ↦ (t ↦ ⟪G(t, ·), f⟫)` into continuous functions.
-/
def greenEvaluationLinear : LegendreSpace →ₗ[ℝ] C(LegendreInterval,ℝ) where
  toFun := greenEvaluation
  map_add' f g := by
    ext t
    change inner ℝ (greenRow t) (f+g)=inner ℝ (greenRow t) f+inner ℝ (greenRow t) g
    exact inner_add_right _ _ _
  map_smul' c f := by
    ext t
    change inner ℝ (greenRow t) (c • f)=c*inner ℝ (greenRow t) f
    exact real_inner_smul_right _ _ _

/-- The bound `‖greenEvaluationLinear f‖ ≤ greenRowBound*‖f‖`. -/
theorem greenEvaluationLinear_bound (f : LegendreSpace) :
    ‖greenEvaluationLinear f‖ ≤ greenRowBound*‖f‖ := by
  change ‖greenEvaluation f‖ ≤ greenRowBound*‖f‖
  have hb : 0 ≤ greenRowBound :=
    mul_nonneg (norm_nonneg (ContinuousMap.toLp (E := ℝ) 2 (volume : Measure LegendreInterval) ℝ))
      (norm_nonneg greenContinuousKernel.curry)
  apply ((greenEvaluation f).norm_le
    (mul_nonneg hb (norm_nonneg f))).mpr
  intro t
  exact (norm_inner_le_norm (𝕜 := ℝ) (greenRow t) f).trans
    (mul_le_mul_of_nonneg_right (greenRow_norm t) (norm_nonneg f))

/-- The continuous-kernel integral operator on Lebesgue L²(0,1). -/
def greenOperator : LegendreSpace →L[ℝ] LegendreSpace :=
  (ContinuousMap.toLp 2 volume ℝ) ∘L
    greenEvaluationLinear.mkContinuous greenRowBound greenEvaluationLinear_bound

/-- The identity `greenOperator f=ᵐ[volume] (fun t : LegendreInterval => inner ℝ (greenRow t)
f)`.
-/
theorem greenOperator_ae (f : LegendreSpace) : greenOperator f=ᵐ[volume]
    (fun t : LegendreInterval => inner ℝ (greenRow t) f) :=
  ContinuousMap.coeFn_toLp volume (greenEvaluation f)

/-- The identity `greenRow t=ᵐ[volume] (fun s : LegendreInterval => green t s)`. -/
theorem greenRow_ae (t : LegendreInterval) : greenRow t=ᵐ[volume]
    (fun s : LegendreInterval => green t s) :=
  ContinuousMap.coeFn_toLp volume (greenContinuousKernel.curry t)

/-- The identity `inner ℝ (greenRow t) (sineHilbertBasis n)=upsilon n t/mu n`. -/
theorem greenRow_eigenfunction (n : ℕ) (t : LegendreInterval)
    (ht : (t:ℝ) ∈ Ioo (0:ℝ) 1) :
    inner ℝ (greenRow t) (sineHilbertBasis n)=upsilon n t/mu n := by
  rw [L2.inner_def]
  have he : (fun s : LegendreInterval => inner ℝ (greenRow t s) (sineHilbertBasis n s))=ᵐ[volume]
      (fun s : LegendreInterval => green t s*upsilon n s) := by
    filter_upwards [greenRow_ae t,sineHilbertBasis_ae n] with s hg hu
    rw [hg,hu]
    change upsilon n s*green t s=green t s*upsilon n s
    ring
  rw [integral_congr_ae he]
  rw [integral_subtype (s := Icc (0:ℝ) 1) measurableSet_Icc (fun s : ℝ => green t s*upsilon n s)]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact green_eigenfunction n ht

/-- The identity `greenOperator (sineHilbertBasis n)=(mu n)⁻¹ • sineHilbertBasis n`. -/
theorem greenOperator_basis (n : ℕ) :
    greenOperator (sineHilbertBasis n)=(mu n)⁻¹ • sineHilbertBasis n := by
  apply Lp.ext
  filter_upwards [greenOperator_ae (sineHilbertBasis n),
    Lp.coeFn_smul (mu n)⁻¹ (sineHilbertBasis n),sineHilbertBasis_ae n,interval_interior_ae]
    with t hg hs hu ht
  rw [hg,greenRow_eigenfunction n t ht,hs]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [hu,div_eq_mul_inv,mul_comm]

/-- The identity `(mu n)⁻¹=(1/2)*Continuum.referenceEigenvalue n`. -/
theorem mu_reference (n : ℕ) : (mu n)⁻¹=(1/2)*Continuum.referenceEigenvalue n := by
  rw [Continuum.referenceEigenvalue_eq]
  dsimp [mu]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
