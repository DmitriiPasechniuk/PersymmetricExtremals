import PersymmetricExtremals.Chains.Continuum.NuclearAlgebra
import Mathlib.Topology.MetricSpace.Cauchy

/-! Nuclear bounds are closed under operator-norm limits.
Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for trace-class
operators. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open scoped InnerProductSpace BigOperators
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The trace-class operators as a submodule of the bounded operators.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
def traceClassSubmodule : Submodule ℝ (E →L[ℝ] E) where
  carrier := IsTraceClass
  zero_mem' := IsTraceClass.zero
  add_mem' := IsTraceClass.add
  smul_mem' := fun c _ h => h.smul c

/-- Trace-class operators with their own nuclear-norm topology. The type is separate from the
operator-norm subtype, so the two topologies cannot be silently interchanged.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
structure TraceClassOperator where
  /-- The underlying continuous linear operator. -/
  val : E →L[ℝ] E
  /-- Proof that the underlying operator is trace class; required to construct an element of this operator space. -/
  property : IsTraceClass val

namespace TraceClassOperator

/-- The trace-class operators are in bijection with the trace-class submodule.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
def equivSubmodule : TraceClassOperator E ≃ traceClassSubmodule E where
  toFun T := ⟨T.val, T.property⟩
  invFun T := ⟨T.val, T.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The instance `AddCommGroup (TraceClassOperator E)`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
instance : AddCommGroup (TraceClassOperator E) := (equivSubmodule E).addCommGroup

/-- The bijection with the trace-class submodule is additive.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
def addEquivSubmodule : TraceClassOperator E ≃+ traceClassSubmodule E :=
  { equivSubmodule E with map_add' := fun _ _ => rfl }

/-- The instance `Module ℝ (TraceClassOperator E)`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
instance : Module ℝ (TraceClassOperator E) := (addEquivSubmodule E).module ℝ

/-- The instance `Norm (TraceClassOperator E)`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
instance : Norm (TraceClassOperator E) := ⟨fun T => (nuclearNorm T.val).toReal⟩

/-- The identity `(S+T).val = S.val+T.val`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
@[simp] theorem val_add (S T : TraceClassOperator E) : (S+T).val = S.val+T.val := rfl
/-- The identity `(c • T).val = c • T.val`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
@[simp] theorem val_smul (c : ℝ) (T : TraceClassOperator E) : (c • T).val = c • T.val := rfl

/-- The identity `S = T`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
@[ext] theorem ext {S T : TraceClassOperator E} (h : S.val = T.val) : S = T := by
  cases S
  cases T
  cases h
  rfl

/-- The nuclear norm makes the trace-class operators a normed space.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
theorem normCore : NormedSpace.Core ℝ (TraceClassOperator E) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c T := by
    change (nuclearNorm (c • T.val)).toReal = ‖c‖ * (nuclearNorm T.val).toReal
    rw [nuclearNorm_toReal_smul T.property, Real.norm_eq_abs]
  norm_triangle S T := nuclearNorm_toReal_add_le S.property T.property
  norm_eq_zero_iff T := by
    change (nuclearNorm T.val).toReal = 0 ↔ T = 0
    rw [nuclearNorm_toReal_eq_zero_iff T.property]
    exact ⟨fun h => ext E h, fun h => congrArg val h⟩

/-- The instance `NormedAddCommGroup (TraceClassOperator E)`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
instance : NormedAddCommGroup (TraceClassOperator E) := NormedAddCommGroup.ofCore (normCore E)
/-- The instance `NormedSpace ℝ (TraceClassOperator E)`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
instance : NormedSpace ℝ (TraceClassOperator E) := NormedSpace.ofCore (normCore E)

/-- The identity `‖T‖ = (nuclearNorm T.val).toReal`.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
theorem norm_def (T : TraceClassOperator E) : ‖T‖ = (nuclearNorm T.val).toReal := rfl

/-- The inclusion is continuous from the nuclear norm to the operator norm.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
def toOperator : TraceClassOperator E →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous
    { toFun := val
      map_add' := val_add E
      map_smul' := val_smul E }
    1 (fun T => by
      change ‖T.val‖ ≤ 1 * (nuclearNorm T.val).toReal
      simpa only [one_mul] using T.property.traceBound.opNorm_le)

end TraceClassOperator

variable {E}

/-- Nuclear bounds are closed under operator-norm limits. This is the finite-frame lower
semicontinuity used for completeness in the stronger norm.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
theorem TraceBound.of_tendsto {T : ℕ → E →L[ℝ] E} {S : E →L[ℝ] E} {C : ℝ}
    (hlim : Filter.Tendsto T Filter.atTop (nhds S))
    (hbound : ∀ᶠ n in Filter.atTop, TraceBound (T n) C) : TraceBound S C := by
  intro k u v hu hv
  have h := ((frameFunctional u v).continuous.tendsto S).comp hlim
  have he : ∀ᶠ n in Filter.atTop, ‖frameFunctional u v (T n)‖ ≤ C := by
    filter_upwards [hbound] with n hn
    simpa only [frameFunctional_apply, Real.norm_eq_abs] using hn k u v hu hv
  simpa only [frameFunctional_apply, Real.norm_eq_abs] using le_of_tendsto h.norm he

namespace TraceClassOperator
variable [CompleteSpace E]

/-- Completeness for the nuclear norm, proved by an operator-norm limit and lower semicontinuity of
every finite-frame pairing.

Source: Simon, Trace Ideals and Their Applications — trace and diagonal summation for
trace-class operators.
-/
instance : CompleteSpace (TraceClassOperator E) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hc := (toOperator E).lipschitzWith.cauchySeq_comp hu
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hc
  change Filter.Tendsto (fun n => (u n).val) Filter.atTop (nhds T) at hT
  have hca := Metric.cauchySeq_iff.mp hu
  obtain ⟨N, hN⟩ := hca 1 (by norm_num)
  have hb : TraceBound (T-(u N).val) 1 := by
    apply TraceBound.of_tendsto (hT.sub tendsto_const_nhds)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    apply ((u n-u N).property.traceBound).mono
    change ‖u n-u N‖ ≤ 1
    have he : ‖u n-u N‖ < 1 := by simpa only [dist_eq_norm] using hN n hn N le_rfl
    exact he.le
  have hfinite : IsTraceClass T := by
    have h := hb.isTraceClass.add (u N).property
    simpa only [sub_add_cancel] using h
  let U : TraceClassOperator E := ⟨T, hfinite⟩
  refine ⟨U, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := hca (ε/2) (by positivity)
  refine ⟨M, fun n hn => ?_⟩
  have hb : TraceBound ((u n).val-T) (ε/2) := by
    apply TraceBound.of_tendsto (tendsto_const_nhds.sub hT)
    filter_upwards [Filter.eventually_ge_atTop M] with m hm
    apply ((u n-u m).property.traceBound).mono
    change ‖u n-u m‖ ≤ ε/2
    have he : ‖u n-u m‖ < ε/2 := by simpa only [dist_eq_norm] using hM n hn m hm
    exact he.le
  change dist (u n) U < ε
  rw [dist_eq_norm]
  exact (nuclearNorm_toReal_le hb).trans_lt (by linarith)

end TraceClassOperator

end
end PersymmetricExtremals.Chains.Continuum
