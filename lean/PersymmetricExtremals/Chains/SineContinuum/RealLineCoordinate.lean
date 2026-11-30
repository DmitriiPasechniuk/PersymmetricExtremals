import PersymmetricExtremals.Chains.SineContinuum.Coordinate
import PersymmetricExtremals.Chains.SineContinuum.EndpointLimits
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! The sine coordinate is an increasing bijection of `(0, 1)` onto the real line.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The limit `Tendsto (fun t : ℝ =>
1-t) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ))`.
-/
theorem reflect_left : Tendsto (fun t : ℝ => 1-t) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hi : Tendsto (fun t : ℝ => t) (𝓝[<] (1:ℝ)) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub hi
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change t < 1 at ht
    exact sub_pos.mpr ht

/-- The limit `Tendsto l (𝓝[<] (1:ℝ))
(𝓝 0)`.
-/
theorem l_right_limit : Tendsto l (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have he (t : ℝ) : r (1-t)=l t := by dsimp [r]; congr 1; ring
  simpa only [Function.comp_def,he] using r_left_limit.comp reflect_left

/-- The limit `Tendsto r (𝓝[<] (1:ℝ))
(𝓝 0)`.
-/
theorem r_right_limit : Tendsto r (𝓝[<] (1:ℝ)) (𝓝 0) := l_left_limit.comp reflect_left

/-- The limit `Tendsto X (𝓝[>] (0:ℝ))
atBot`.
-/
theorem X_left_limit : Tendsto X (𝓝[>] (0:ℝ)) atBot := by
  have hr := tendsto_log_atTop.comp ratio_left_limit
  have hn := hr.const_mul_atTop_of_neg (by norm_num : (-1/2:ℝ)<0)
  apply hn.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with t ht
  dsimp [ratio,X]
  rw [log_div (r_positive ht).ne' (l_positive ht).ne']
  ring

/-- The limit `Tendsto X (𝓝[<] (1:ℝ))
atTop`.
-/
theorem X_right_limit : Tendsto X (𝓝[<] (1:ℝ)) atTop := by
  have hl := X_left_limit.comp reflect_left
  have hn := tendsto_neg_atBot_atTop.comp hl
  have he (t : ℝ) : -X (1-t)=X t := by rw [X_reflect,neg_neg]
  simpa only [Function.comp_def,he] using hn

/-- The sine coordinate `X` maps `(0, 1)` onto the real line. -/
theorem X_surjective : SurjOn X (Ioo (0:ℝ) 1) univ := by
  apply X_continuousOn.surjOn_of_tendsto ⟨1/2,by norm_num⟩
  · exact (tendsto_comp_coe_Ioo_atBot (by norm_num : (0:ℝ)<1)).mpr X_left_limit
  · exact (tendsto_comp_coe_Ioo_atTop (by norm_num : (0:ℝ)<1)).mpr X_right_limit

/-- The sine coordinate as an order isomorphism from `(0, 1)` onto `ℝ`.
-/
def coordinateIso : Ioo (0:ℝ) 1 ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun t => X t)
    (fun a b hab => X_strictMono a.property b.property hab)
    (fun x => by obtain ⟨t,ht,hX⟩ := X_surjective (mem_univ x); exact ⟨⟨t,ht⟩,hX⟩)

/-- The identity `coordinateIso t=X t`. -/
theorem coordinateIso_apply (t : Ioo (0:ℝ) 1) : coordinateIso t=X t :=
  congrFun (StrictMono.coe_orderIsoOfSurjective _ _ _) t

/-- The inverse `T` of the sine coordinate. -/
def T (x : ℝ) : ℝ := (coordinateIso.symm x : ℝ)

/-- Membership: `T x ∈ Ioo (0:ℝ) 1`. -/
theorem T_mem (x : ℝ) : T x ∈ Ioo (0:ℝ) 1 := (coordinateIso.symm x).property

/-- The identity `X (T x)=x`. -/
theorem X_T (x : ℝ) : X (T x)=x := by
  have h := coordinateIso.apply_symm_apply x
  rw [coordinateIso_apply] at h
  exact h

/-- The identity `T (X t)=t`. -/
theorem T_X {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : T (X t)=t := by
  have h := congrArg Subtype.val (coordinateIso.symm_apply_apply ⟨t,ht⟩)
  rw [coordinateIso_apply] at h
  exact h

/-- Continuity: `Continuous T`. -/
theorem T_continuous : Continuous T :=
  continuous_subtype_val.comp coordinateIso.symm.toHomeomorph.continuous

end
end PersymmetricExtremals.Chains.SineContinuum
