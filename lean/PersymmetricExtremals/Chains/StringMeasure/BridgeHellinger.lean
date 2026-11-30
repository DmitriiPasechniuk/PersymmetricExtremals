import PersymmetricExtremals.Chains.StringMeasure.BridgeSpace
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

namespace PersymmetricExtremals.Chains.StringMeasure

open Real Set MeasureTheory
open scoped ENNReal

noncomputable section

/-- The square root of the Radon–Nikodym derivative, in the real-valued convention of §4. -/
def bridgeRootDensity (θ μ : Measure UnitPoint) (s : UnitPoint) : ℝ :=
  sqrt ((θ.rnDeriv μ s).toReal)

private def bridgeHellingerDensity (θ θ₀ μ : Measure UnitPoint) (s : UnitPoint) : ℝ≥0∞ :=
  ENNReal.ofReal ((bridgeRootDensity θ μ s-bridgeRootDensity θ₀ μ s)^2)

/-- The Hellinger measure computed with one common dominating measure. -/
def bridgeHellingerUsing (θ θ₀ μ : Measure UnitPoint) : Measure UnitPoint :=
  μ.withDensity (bridgeHellingerDensity θ θ₀ μ)

/-- The common dominating measure of the article is `θ+dp`. -/
def bridgeHellinger (θ θ₀ : Measure UnitPoint) : Measure UnitPoint :=
  bridgeHellingerUsing θ θ₀ (θ+θ₀)

theorem bridgeRootDensity_measurable (θ μ : Measure UnitPoint) : Measurable (bridgeRootDensity θ μ) :=
  continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv θ μ).ennreal_toReal

private theorem bridgeHellingerDensity_measurable (θ θ₀ μ : Measure UnitPoint) :
    Measurable (bridgeHellingerDensity θ θ₀ μ) :=
  (((bridgeRootDensity_measurable θ μ).sub (bridgeRootDensity_measurable θ₀ μ)).pow_const 2).ennreal_ofReal

theorem bridgeRootDensity_sq (θ μ : Measure UnitPoint) (s : UnitPoint) :
    bridgeRootDensity θ μ s ^ 2 = (θ.rnDeriv μ s).toReal := sq_sqrt ENNReal.toReal_nonneg

private theorem bridgeHellingerUsing_push (θ θ₀ μ κ : Measure UnitPoint)
    [SigmaFinite θ] [SigmaFinite θ₀] [SigmaFinite μ] [SigmaFinite κ]
    (hθ : θ ≪ μ) (hθ₀ : θ₀ ≪ μ) (hμ : μ ≪ κ) :
    bridgeHellingerUsing θ θ₀ μ = bridgeHellingerUsing θ θ₀ κ := by
  calc
    _ = κ.withDensity (μ.rnDeriv κ * bridgeHellingerDensity θ θ₀ μ) := by
      rw [withDensity_mul κ (Measure.measurable_rnDeriv μ κ) (bridgeHellingerDensity_measurable θ θ₀ μ),
        Measure.withDensity_rnDeriv_eq μ κ hμ]
      rfl
    _ = _ := by
      unfold bridgeHellingerUsing
      apply withDensity_congr_ae
      filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := κ) hθ,
        Measure.rnDeriv_mul_rnDeriv (κ := κ) hθ₀,Measure.rnDeriv_ne_top μ κ] with s h₁ h₂ hfin
      have hS : bridgeRootDensity θ κ s=bridgeRootDensity θ μ s*bridgeRootDensity μ κ s := by
        unfold bridgeRootDensity
        change θ.rnDeriv μ s * μ.rnDeriv κ s = θ.rnDeriv κ s at h₁
        rw [← h₁,ENNReal.toReal_mul,sqrt_mul ENNReal.toReal_nonneg]
      have hT : bridgeRootDensity θ₀ κ s=bridgeRootDensity θ₀ μ s*bridgeRootDensity μ κ s := by
        unfold bridgeRootDensity
        change θ₀.rnDeriv μ s * μ.rnDeriv κ s = θ₀.rnDeriv κ s at h₂
        rw [← h₂,ENNReal.toReal_mul,sqrt_mul ENNReal.toReal_nonneg]
      change μ.rnDeriv κ s*ENNReal.ofReal ((bridgeRootDensity θ μ s-bridgeRootDensity θ₀ μ s)^2) =
        ENNReal.ofReal ((bridgeRootDensity θ κ s-bridgeRootDensity θ₀ κ s)^2)
      rw [hS,hT,← sub_mul,mul_pow,bridgeRootDensity_sq,
        ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_toReal hfin,mul_comm]

theorem bridgeHellinger_independent (θ θ₀ μ : Measure UnitPoint)
    [IsFiniteMeasure θ] [IsFiniteMeasure θ₀] [SigmaFinite μ]
    (hθ : θ ≪ μ) (hθ₀ : θ₀ ≪ μ) : bridgeHellingerUsing θ θ₀ μ=bridgeHellinger θ θ₀ := by
  let τ := μ+(θ+θ₀)
  have hμ : μ ≪ τ := Measure.AbsolutelyContinuous.rfl.add_right _
  have hsum : θ+θ₀ ≪ τ := Measure.AbsolutelyContinuous.rfl.add_right' _
  calc
    _ = bridgeHellingerUsing θ θ₀ τ := bridgeHellingerUsing_push θ θ₀ μ τ hθ hθ₀ hμ
    _ = _ := (bridgeHellingerUsing_push θ θ₀ (θ+θ₀) τ
      (Measure.AbsolutelyContinuous.rfl.add_right _) (Measure.AbsolutelyContinuous.rfl.add_right' _) hsum).symm

/-- Decomposition into the absolutely continuous Hellinger density and the singular part. -/
theorem bridgeHellinger_decomposition (θ θ₀ : Measure UnitPoint)
    [IsFiniteMeasure θ] [IsFiniteMeasure θ₀] :
    bridgeHellinger θ θ₀ = θ₀.withDensity (fun s => ENNReal.ofReal ((bridgeRootDensity θ θ₀ s-1)^2))+
      θ.singularPart θ₀ := by
  let σ := θ.singularPart θ₀
  let μ := θ₀+σ
  have hsing : σ ⟂ₘ θ₀ := Measure.mutuallySingular_singularPart θ θ₀
  have hθ₀ : θ₀ ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right _
  have hσ : σ ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' _
  have hθ : θ ≪ μ := by
    conv_lhs => rw [θ.haveLebesgueDecomposition_add θ₀]
    exact hσ.add_left ((withDensity_absolutelyContinuous _ _).trans hθ₀)
  have hν₁ : θ.rnDeriv μ =ᵐ[θ₀] θ.rnDeriv θ₀ :=
    Measure.rnDeriv_add_right_of_mutuallySingular hsing.symm
  have hν₀ : θ₀.rnDeriv μ =ᵐ[θ₀] fun _ => 1 :=
    (Measure.rnDeriv_add_right_of_mutuallySingular hsing.symm).trans (Measure.rnDeriv_self θ₀)
  have hσ₀ : θ₀.rnDeriv μ =ᵐ[σ] fun _ => 0 := by
    dsimp only [μ]
    rw [add_comm]
    exact (Measure.rnDeriv_add_right_of_mutuallySingular hsing).trans hsing.symm.rnDeriv_ae_eq_zero
  have hσR : θ.rnDeriv σ =ᵐ[σ] fun _ => 1 := by
    conv_lhs => rw [θ.haveLebesgueDecomposition_add θ₀]
    have h := Measure.rnDeriv_add' σ (θ₀.withDensity (θ.rnDeriv θ₀)) σ
    have ha : θ₀.withDensity (θ.rnDeriv θ₀) ⟂ₘ σ := hsing.symm.withDensity
    filter_upwards [h,Measure.rnDeriv_self σ,ha.rnDeriv_ae_eq_zero]
      with s h' hS hA
    simpa only [Pi.add_apply,hS,hA,Pi.zero_apply,add_zero] using h'
  have hσ₁ : θ.rnDeriv μ =ᵐ[σ] fun _ => 1 := by
    dsimp only [μ]
    rw [add_comm]
    exact (Measure.rnDeriv_add_right_of_mutuallySingular hsing).trans hσR
  rw [← bridgeHellinger_independent θ θ₀ μ hθ hθ₀,bridgeHellingerUsing,show μ=θ₀+σ from rfl,
    withDensity_add_measure]
  congr 1
  · apply withDensity_congr_ae
    filter_upwards [hν₁,hν₀] with s hs₁ hs₀
    change bridgeHellingerDensity θ θ₀ μ s=ENNReal.ofReal ((bridgeRootDensity θ θ₀ s-1)^2)
    unfold bridgeHellingerDensity bridgeRootDensity
    rw [hs₁,hs₀,ENNReal.toReal_one,sqrt_one]
  · change σ.withDensity (bridgeHellingerDensity θ θ₀ μ)=σ
    conv_rhs => rw [← withDensity_one (μ := σ)]
    apply withDensity_congr_ae
    filter_upwards [hσ₁,hσ₀] with s hs₁ hs₀
    change bridgeHellingerDensity θ θ₀ μ s=1
    unfold bridgeHellingerDensity bridgeRootDensity
    rw [hs₁,hs₀,ENNReal.toReal_one,ENNReal.toReal_zero,
      sqrt_one,sqrt_zero,sub_zero,one_pow,ENNReal.ofReal_one]

theorem bridgeRootDensity_ae_le_one (θ μ : Measure UnitPoint) [IsFiniteMeasure μ]
    (h : θ≤μ) : ∀ᵐ s ∂μ, bridgeRootDensity θ μ s≤1 := by
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with s hs
  unfold bridgeRootDensity
  rw [← sqrt_one]
  apply sqrt_le_sqrt
  exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hs)
    ENNReal.one_ne_top).2 hs).trans_eq ENNReal.toReal_one

theorem bridgeHellinger_le_add (θ θ₀ : Measure UnitPoint)
    [IsFiniteMeasure θ] [IsFiniteMeasure θ₀] : bridgeHellinger θ θ₀≤θ+θ₀ := by
  unfold bridgeHellinger bridgeHellingerUsing
  conv_rhs => rw [← withDensity_one (μ := θ+θ₀)]
  apply withDensity_mono
  filter_upwards [bridgeRootDensity_ae_le_one θ (θ+θ₀) (Measure.le_add_right le_rfl),
    bridgeRootDensity_ae_le_one θ₀ (θ+θ₀) (Measure.le_add_left le_rfl)] with s hS hT
  have h₁ : 0≤bridgeRootDensity θ (θ+θ₀) s := sqrt_nonneg _
  have h₂ : 0≤bridgeRootDensity θ₀ (θ+θ₀) s := sqrt_nonneg _
  have hAbs : |bridgeRootDensity θ (θ+θ₀) s-bridgeRootDensity θ₀ (θ+θ₀) s|≤1 := by
    rw [abs_le]
    constructor <;> linarith
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  rw [sq_abs,one_pow] at hSq
  change ENNReal.ofReal ((bridgeRootDensity θ (θ+θ₀) s-bridgeRootDensity θ₀ (θ+θ₀) s)^2)≤1
  exact (ENNReal.ofReal_le_ofReal hSq).trans_eq ENNReal.ofReal_one

instance bridgeHellinger_finite (θ θ₀ : Measure UnitPoint) [IsFiniteMeasure θ] [IsFiniteMeasure θ₀] :
    IsFiniteMeasure (bridgeHellinger θ θ₀) := isFiniteMeasure_of_le _ (bridgeHellinger_le_add θ θ₀)

theorem bridgeRootDensity_integrable (θ θ₀ : Measure UnitPoint) [IsFiniteMeasure θ] [IsFiniteMeasure θ₀] :
    Integrable (bridgeRootDensity θ θ₀) θ₀ := by
  have hI : Integrable (fun s => (θ.rnDeriv θ₀ s).toReal) θ₀ := Measure.integrable_toReal_rnDeriv
  refine (hI.add (integrable_const (1:ℝ))).mono' (bridgeRootDensity_measurable θ θ₀).aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  have hn : 0≤bridgeRootDensity θ θ₀ s := sqrt_nonneg _
  rw [Real.norm_of_nonneg hn]
  change bridgeRootDensity θ θ₀ s≤(θ.rnDeriv θ₀ s).toReal+1
  nlinarith only [bridgeRootDensity_sq θ θ₀ s,sq_nonneg (bridgeRootDensity θ θ₀ s-1/2)]

theorem bridgeHellinger_total (θ θ₀ : Measure UnitPoint)
    [IsProbabilityMeasure θ] [IsProbabilityMeasure θ₀] :
    (bridgeHellinger θ θ₀).real univ=2-2*(∫ s, bridgeRootDensity θ θ₀ s ∂θ₀) ∧
    (bridgeHellinger θ θ₀).real univ≤2 := by
  let α (s : UnitPoint) := (θ.rnDeriv θ₀ s).toReal
  let ρ := bridgeRootDensity θ θ₀
  let d (s : UnitPoint) := (ρ s-1)^2
  let σ := θ.singularPart θ₀
  have hα : Integrable α θ₀ := Measure.integrable_toReal_rnDeriv
  have hρ : Integrable ρ θ₀ := bridgeRootDensity_integrable θ θ₀
  have hAdd : Integrable (fun s => α s+1) θ₀ := hα.add (integrable_const _)
  have hMul : Integrable (fun s => 2*ρ s) θ₀ := hρ.const_mul _
  have hD : d = fun s => α s+1-2*ρ s := by
    funext s
    dsimp only [d,ρ,α]
    nlinarith only [bridgeRootDensity_sq θ θ₀ s]
  have hI : Integrable d θ₀ := by
    rw [hD]
    exact hAdd.sub hMul
  have hd : θ₀.withDensity (fun s => ENNReal.ofReal (d s)) univ=ENNReal.ofReal (∫ s, d s ∂θ₀) := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => sq_nonneg _)]
  have hExp : (∫ s, d s ∂θ₀)=(∫ s, α s ∂θ₀)+1-2*(∫ s, ρ s ∂θ₀) := by
    calc
      _ = ∫ s, α s+1-2*ρ s ∂θ₀ := congrArg (fun f : UnitPoint → ℝ => ∫ s, f s ∂θ₀) hD
      _ = (∫ s, α s+1 ∂θ₀)-(∫ s, 2*ρ s ∂θ₀) := integral_sub hAdd hMul
      _ = _ := by
        rw [integral_add hα (integrable_const (1:ℝ)),integral_const,probReal_univ,one_smul,
          integral_const_mul]
  have hTotal : (bridgeHellinger θ θ₀).real univ=2-2*(∫ s, ρ s ∂θ₀) := by
    rw [bridgeHellinger_decomposition,measureReal_def,Measure.add_apply]
    change (θ₀.withDensity (fun s => ENNReal.ofReal (d s)) univ+σ univ).toReal=_
    rw [hd,ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top σ _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    rw [hExp]
    change (∫ s, α s ∂θ₀)+1-2*(∫ s, ρ s ∂θ₀)+σ.real univ=_
    rw [show (∫ s, α s ∂θ₀) = θ.real univ-σ.real univ from Measure.integral_toReal_rnDeriv',probReal_univ]
    ring
  refine ⟨hTotal,?_⟩
  rw [hTotal]
  have hnon : 0≤∫ s, ρ s ∂θ₀ := integral_nonneg fun _ => sqrt_nonneg _
  linarith

end
end PersymmetricExtremals.Chains.StringMeasure
