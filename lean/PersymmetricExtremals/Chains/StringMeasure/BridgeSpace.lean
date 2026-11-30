import PersymmetricExtremals.Chains.StringMeasure.Bridge
import Mathlib.Analysis.InnerProductSpace.Reproducing

namespace PersymmetricExtremals.Chains.StringMeasure

open Set MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace Topology

noncomputable section

abbrev UnitPoint := Ioo (0 : ℝ) 1
abbrev BridgeAmbient := Lp ℝ 2 unitMeasure

theorem bridgeKernel_continuous (s : UnitPoint) :
    Continuous (fun t : UnitPoint => bridgeKernel t s) := by
  unfold bridgeKernel
  apply Continuous.div
  · fun_prop
  · unfold bridgeWeight
    fun_prop
  · exact fun t => (mul_pos (bridgeWeight_pos t.property) (bridgeWeight_pos s.property)).ne'

theorem bridgeFeature_continuous : Continuous bridgeFeature := by
  apply continuous_iff_continuousAt.2
  intro s
  apply tendsto_iff_dist_tendsto_zero.2
  have h (t : UnitPoint) :
      dist (bridgeFeature t) (bridgeFeature s) = sqrt (2 - 2 * bridgeKernel t s) := by
    rw [dist_eq_norm, ← sqrt_sq (norm_nonneg _), norm_sub_sq_real, bridgeFeature_inner,
      bridgeFeature_norm, bridgeFeature_norm]
    congr 1
    ring
  simp_rw [h]
  have hc : Continuous (fun t : UnitPoint => sqrt (2 - 2 * bridgeKernel t s)) :=
    continuous_sqrt.comp (continuous_const.sub (continuous_const.mul (bridgeKernel_continuous s)))
  simpa only [bridgeKernel_diagonal s.property, mul_one, sub_self, sqrt_zero] using hc.tendsto s

private def bridgeSpan : Submodule ℝ BridgeAmbient := Submodule.span ℝ (range bridgeFeature)

/-- The closed span of the normalized Dirichlet features. -/
def bridgeSpace : Submodule ℝ BridgeAmbient := bridgeSpanᗮᗮ

instance bridgeSpace_complete : CompleteSpace bridgeSpace := by
  unfold bridgeSpace
  infer_instance

def bridgeRepresenter (s : UnitPoint) : bridgeSpace :=
  ⟨bridgeFeature s, (Submodule.le_orthogonal_orthogonal bridgeSpan)
    (Submodule.subset_span (mem_range_self s))⟩

theorem bridgeRepresenter_continuous : Continuous bridgeRepresenter :=
  bridgeFeature_continuous.subtype_mk _

theorem bridgeRepresenter_inner (s t : UnitPoint) :
    ⟪bridgeRepresenter s, bridgeRepresenter t⟫_ℝ = bridgeKernel s t :=
  bridgeFeature_inner s t

theorem bridgeRepresenter_norm (s : UnitPoint) : ‖bridgeRepresenter s‖ = 1 :=
  bridgeFeature_norm s

private def bridgeEval (s : UnitPoint) : bridgeSpace →L[ℝ] ℝ :=
  innerSL ℝ (bridgeRepresenter s)

instance bridgeSpace_rkhs : RKHS ℝ bridgeSpace UnitPoint ℝ where
  coeCLM := ContinuousLinearMap.pi bridgeEval
  coeCLM_injective := (injective_iff_map_eq_zero _).mpr fun f hf => by
    have hf' (s : UnitPoint) : ⟪bridgeFeature s, (f : BridgeAmbient)⟫_ℝ = 0 := congrFun hf s
    have hm : (f : BridgeAmbient) ∈ bridgeSpanᗮ := by
      apply (Submodule.mem_orthogonal _ _).2
      intro u hu
      exact Submodule.span_induction (p := fun u _ => ⟪u, (f : BridgeAmbient)⟫_ℝ = 0)
        (by rintro _ ⟨s, rfl⟩; exact hf' s) (by simp)
        (fun x y _ _ hx hy => by simp [inner_add_left, hx, hy])
        (fun c x _ hx => by simp [inner_smul_left, hx]) hu
    exact Subtype.ext (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hm f.property))

theorem bridgeSpace_apply (f : bridgeSpace) (s : UnitPoint) :
    f s = ⟪bridgeRepresenter s, f⟫_ℝ := rfl

theorem bridgeSpace_reproducing (s t : UnitPoint) :
    bridgeRepresenter t s = bridgeKernel s t :=
  bridgeRepresenter_inner s t

end
end PersymmetricExtremals.Chains.StringMeasure
