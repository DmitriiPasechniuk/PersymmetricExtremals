import PersymmetricExtremals.Chains.StringMeasure.SpectralIndex
import PersymmetricExtremals.Chains.StringMeasure.StringBridgeEquivalence
import PersymmetricExtremals.Chains.Continuum.GramEigenvalues
import PersymmetricExtremals.Chains.Continuum.SpectralTrace

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory Filter InnerProductSpace Module
open scoped Classical InnerProductSpace

noncomputable section

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

private theorem compact_integral_rankOne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (k : UnitPoint → H)
    (hk : Continuous k) (hn : ∀ s, ‖k s‖ = 1) :
    IsCompactOperator ((∫ s : UnitPoint, rankOne ℝ (k s) (k s) ∂θ) : H →L[ℝ] H) := by
  let S := compactOperator (RingHom.id ℝ) H H
  let g (s : UnitPoint) := rankOne ℝ (k s) (k s)
  have hC : Continuous g := (((rankOne ℝ (E := H) (F := H)).continuous.comp hk).clm_apply hk)
  have hI : Integrable g θ := (integrable_const (μ := θ) (1:ℝ)).mono'
    hC.aestronglyMeasurable (Eventually.of_forall fun s => by
      unfold g
      rw [norm_rankOne,hn,one_mul])
  have hS : IsClosed (S : Set (H →L[ℝ] H)) := isClosed_setOfPred_isCompactOperator
  have hmem : ∀ᵐ s ∂θ, g s ∈ S :=
    Eventually.of_forall fun s => rankOne_isCompact (k s) (k s)
  exact integral_mem_closedSubmodule S hS hI hmem

theorem bridgeCovariance_isCompact : IsCompactOperator (bridgeCovariance θ) := by
  rw [bridgeCovariance_eq_integral]
  exact compact_integral_rankOne θ bridgeRepresenter bridgeRepresenter_continuous bridgeRepresenter_norm

theorem bridgeIntegralOperator_isCompact : IsCompactOperator (bridgeIntegralOperator θ) := by
  have h := isCompact_of_adjoint_comp (bridgeSampling θ) (bridgeCovariance_isCompact θ)
  exact h.comp_clm (bridgeSampling θ).adjoint

def bridgeCovarianceData : PositiveSpectralData (bridgeCovariance θ) :=
  positiveSpectralData _ (bridgeCovariance_isCompact θ) (bridgeCovariance_positive θ)
    (bridgeCovariance_traceClass θ)

def bridgeIntegralData : PositiveSpectralData (bridgeIntegralOperator θ) :=
  positiveSpectralData _ (bridgeIntegralOperator_isCompact θ) (bridgeIntegralOperator_positive θ)
    (bridgeIntegralOperator_traceClass θ)

theorem bridge_sorted_levels_eq (n : ℕ) :
    (bridgeCovarianceData θ).eigenvalue n = (bridgeIntegralData θ).eigenvalue n :=
  congrFun (gram_eigenvalue_eq (bridgeSampling θ) (bridgeCovarianceData θ) (bridgeIntegralData θ)) n

private theorem spectralSelection_of_positive {ι : Type*} {e : ι → ℝ} (hs : Summable e)
    {n : ℕ} (hn : 0 < spectralSorted hs n) :
    ∃ i, e i = spectralSorted hs n ∧ i ∉ spectralSelected hs n ∧ i ∈ spectralSelected hs (n+1) := by
  cases hi : spectralNext hs (spectralSelected hs n) with
  | none => simp only [spectralSorted,hi,Option.elim_none,lt_irrefl] at hn
  | some i =>
    refine ⟨i,(spectralSorted_eq hs hi).symm,(spectralNext_some hs hi).1,?_⟩
    rw [spectralSelected,hi]
    exact Finset.mem_insert_self _ _

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

include hm hc in
private theorem packingLevel_strictAnti : StrictAnti m.eigenvalue := by
  intro j k hjk
  let D := m.featureSpectralData
  change D.eigenvalue k < D.eigenvalue j
  apply lt_of_le_of_ne (D.eigenvalue_antitone hjk.le)
  intro he
  obtain ⟨i,hi,_,his⟩ := spectralSelection_of_positive D.summable (n := j)
    (packingKernel_eigenvalue_pos m hm j)
  obtain ⟨q,hq,hqs,_⟩ := spectralSelection_of_positive D.summable (n := k)
    (packingKernel_eigenvalue_pos m hm k)
  obtain ⟨hfin,hrank⟩ := m.feature_eigenspace_dimension (packingKernel_eigenvalue_pos m hm j).ne' hc
  have hh := D.index_unique hfin hrank hi (hq.trans he)
  exact hqs (hh ▸ spectralSelected_mono D.summable (Nat.succ_le_of_lt hjk) his)

/-- These are the candidate positive bridge eigenvalues in decreasing order.
Their order comes from the packing eigenvalues. -/
def bridgeLevelFromString (n : ℕ) : ℝ :=
  1/(stringLevel m hm (m.eigenvalue (n+1))*halfMeanDistance m hm hc)

theorem bridgeLevelFromString_pos (n : ℕ) : 0 < bridgeLevelFromString m hm hc n :=
  one_div_pos.mpr (mul_pos (freeString_level_tail_pos m hm hc n) (string_halfMeanDistance_pos m hm hc))

theorem bridgeLevelFromString_strictAnti : StrictAnti (bridgeLevelFromString m hm hc) := by
  intro j k hjk
  have hj := freeString_level_tail_pos m hm hc j
  have hk := freeString_level_tail_pos m hm hc k
  have hB := string_halfMeanDistance_pos m hm hc
  have hμj := packingKernel_eigenvalue_pos m hm (j+1)
  have hμk := packingKernel_eigenvalue_pos m hm (k+1)
  have hμ := packingLevel_strictAnti m hm hc (Nat.succ_lt_succ hjk)
  have hInv : 2 / m.eigenvalue (j+1) < 2 / m.eigenvalue (k+1) := by
    apply (div_lt_div_iff₀ hμj hμk).2
    linarith
  apply one_div_lt_one_div_of_lt (mul_pos hj hB)
  apply mul_lt_mul_of_pos_right _ hB
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hInv _) (varpi_pos m hm hc)

theorem bridgeLevelFromString_equation (n : ℕ) :
    ∃ ψ : BridgeL2 (stringThetaUnit m hm hc), ψ ≠ 0 ∧
      bridgeIntegralOperator (stringThetaUnit m hm hc) ψ = bridgeLevelFromString m hm hc n • ψ := by
  obtain ⟨g,hgn,hg⟩ := packingKernel_sorted_eigenvector m hm (n+1)
  have hμ := (packingKernel_eigenvalue_pos m hm (n+1)).ne'
  have hτ := (freeString_level_tail_pos m hm hc n).ne'
  have hf := kernelEigen_freeStringMode m hm hc hμ hg
  obtain ⟨ψ,hrep,hψ⟩ := freeString_bridge_eigen_eq m hm hc hτ hf
  exact ⟨ψ,freeString_bridge_nonzero m hm hc hτ hf (stringEigenRep_nonzero m hm hc hμ hgn hg) hrep,hψ⟩

theorem bridge_positive_levels_exhaust {l : ℝ} (hl : 0 < l)
    {ψ : BridgeL2 (stringThetaUnit m hm hc)} (hψn : ψ ≠ 0)
    (hψ : bridgeIntegralOperator (stringThetaUnit m hm hc) ψ = l • ψ) :
    ∃ n, l = bridgeLevelFromString m hm hc n := by
  let b := halfMeanDistance m hm hc
  have hb : 0 < b := string_halfMeanDistance_pos m hm hc
  obtain ⟨f,hf,hrep⟩ := bridge_freeString m hm hc hl.ne' hψ
  have hfn : f ≠ 0 := by
    intro h
    apply hψn
    apply Lp.ext
    have hzero : ψ =ᵐ[stringThetaUnit m hm hc] (fun _ => 0) := by
      filter_upwards [hrep] with s hs
      simpa [h,stringQuantilePrimitive] using hs
    exact hzero.trans (Lp.coeFn_zero ℝ 2 _).symm
  have hτ : 0 < 1/(l*b) := one_div_pos.mpr (mul_pos hl hb)
  obtain ⟨n,hn⟩ := (freeString_positive_levels m hm hc hτ).1 ⟨f,hfn,hf⟩
  refine ⟨n,?_⟩
  change l = 1/(stringLevel m hm (m.eigenvalue (n+1))*b)
  rw [← hn]
  field_simp [hl.ne',hb.ne']

private theorem bridgeLevelFromString_dimension (n : ℕ) :
    let S := End.eigenspace (bridgeIntegralOperator (stringThetaUnit m hm hc)).toLinearMap
      (bridgeLevelFromString m hm hc n)
    FiniteDimensional ℝ S ∧ Module.finrank ℝ S ≤ 1 := by
  let a := m.eigenvalue (n+1)
  have ha : a ≠ 0 := (packingKernel_eigenvalue_pos m hm (n+1)).ne'
  let e := packingBridgeEigenspaceEquiv m hm hc ha (freeString_level_tail_pos m hm hc n).ne'
  obtain ⟨hfin,hrank⟩ := m.feature_eigenspace_dimension ha hc
  let : FiniteDimensional ℝ (End.eigenspace m.featureGram.toLinearMap a) := hfin
  let e' := (m.eigenspaceEquiv ha).trans e
  exact ⟨FiniteDimensional.of_injective e'.symm.toLinearMap e'.symm.injective,
    e'.finrank_eq.symm.trans_le hrank⟩

/-- The selected list is that of the bridge integral operator,
with its multiplicities. -/
theorem bridgeIntegralData_eigenvalue (n : ℕ) :
    (bridgeIntegralData (stringThetaUnit m hm hc)).eigenvalue n = bridgeLevelFromString m hm hc n := by
  let θ := stringThetaUnit m hm hc
  let D := bridgeIntegralData θ
  have hidx (q : ℕ) : ∃ i : D.Index, D.eig i = bridgeLevelFromString m hm hc q := by
    obtain ⟨ψ,hψn,hψ⟩ := bridgeLevelFromString_equation m hm hc q
    exact D.index_of_eigenvector (bridgeIntegralOperator_positive θ).isSymmetric hψn hψ
  let i (q : ℕ) := (hidx q).choose
  have he (q : ℕ) : D.eig (i q) = bridgeLevelFromString m hm hc q := (hidx q).choose_spec
  have hd : StrictAnti (D.eig ∘ i) := by
    intro a b hab
    change D.eig (i b) < D.eig (i a)
    rw [he,he]
    exact bridgeLevelFromString_strictAnti m hm hc hab
  have hpos (q : ℕ) : 0 < D.eig (i q) := (he q).symm ▸ bridgeLevelFromString_pos m hm hc q
  have hEx (k : D.Index) (hk : 0 < D.eig k) : ∃ q, i q = k := by
    have hne : D.basis k ≠ 0 := D.basis.orthonormal.ne_zero k
    obtain ⟨q,hq⟩ := bridge_positive_levels_exhaust m hm hc hk hne (D.equation k)
    obtain ⟨hf,hr⟩ := bridgeLevelFromString_dimension m hm hc q
    exact ⟨q,D.index_unique hf hr (he q) hq⟩
  exact (spectralSorted_of_positive_enumeration D.summable i hd hpos hEx n).trans (he n)

theorem bridgeLevelFromString_shape (n : ℕ) :
    bridgeLevelFromString m hm hc n = transformedEigenvalue m n / stringShape m hm hc := by
  let a := m.eigenvalue (n+1)
  let a₀ := m.eigenvalue 0
  have ha : 0 < a := packingKernel_eigenvalue_pos m hm (n+1)
  have h0 : 0 < a₀ := packingKernel_eigenvalue_pos m hm 0
  have hlt : a < a₀ := packingKernel_tail_strict m hm hc n
  have hb := string_halfMeanDistance_pos m hm hc
  have hv := varpi_pos m hm hc
  unfold bridgeLevelFromString stringLevel stringShape transformedEigenvalue normalizedEigenvalue coupling
  change (1 / ((varpi m hm*(2/a-2/a₀))*halfMeanDistance m hm hc)) =
    (a/a₀/(1-a/a₀))/(2/a₀*varpi m hm*halfMeanDistance m hm hc)
  have hsub : a₀-a ≠ 0 := (sub_pos.mpr hlt).ne'
  field_simp [ha.ne',h0.ne',hb.ne',hv.ne',hsub]

theorem stringShape_hasSum_transformed :
    HasSum (transformedEigenvalue m) (stringShape m hm hc) := by
  let θ := stringThetaUnit m hm hc
  let D := bridgeIntegralData θ
  have ht := (D.hasSum_trace_eigenvalues D.basis).unique
    (bridgeIntegralOperator_hasSum_trace θ D.basis)
  have hs : HasSum D.eigenvalue 1 := ht ▸ D.eigenvalue_summable.hasSum
  have hShape : stringShape m hm hc ≠ 0 := by
    unfold stringShape coupling
    exact (mul_pos (mul_pos (div_pos (by norm_num) (packingKernel_eigenvalue_pos m hm 0))
      (varpi_pos m hm hc)) (string_halfMeanDistance_pos m hm hc)).ne'
  convert hs.mul_left (stringShape m hm hc) using 1
  · funext n
    rw [show D.eigenvalue n = bridgeLevelFromString m hm hc n from bridgeIntegralData_eigenvalue m hm hc n,
      bridgeLevelFromString_shape,mul_div_cancel₀ _ hShape]
  · rw [mul_one]

end
end PersymmetricExtremals.Chains.StringMeasure
