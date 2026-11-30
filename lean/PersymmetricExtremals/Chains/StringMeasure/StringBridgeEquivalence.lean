import PersymmetricExtremals.Chains.StringMeasure.BridgeGreenEigenfunction
import PersymmetricExtremals.Chains.StringMeasure.StringGreenReconstruction
import PersymmetricExtremals.Chains.StringMeasure.StringBridgeNonzero
import PersymmetricExtremals.Chains.StringMeasure.FreeStringSpectrum

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState Sobolev MeasureTheory Filter Set Module
open scoped ENNReal InnerProductSpace

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem bridge_freeString {l : ℝ} (hl : l ≠ 0)
    {ψ : BridgeL2 (stringThetaUnit m hm hc)}
    (hψ : bridgeIntegralOperator (stringThetaUnit m hm hc) ψ = l • ψ) :
    ∃ f : ℝ → ℝ, FreeStringMode m hm hc (1/(l*halfMeanDistance m hm hc)) f ∧
      (ψ =ᵐ[stringThetaUnit m hm hc] fun s =>
        stringQuantilePrimitive m hm hc f s / bridgeWeight s) := by
  obtain ⟨a,haM,haI,ha0,ha1,haψ,hG,_⟩ := bridge_probability_Green m hm hc hl hψ
  obtain ⟨f,hf,hA⟩ := probabilityGreen_freeString m hm hc haM ha0 ha1 _ haI hG
  refine ⟨f,hf,haψ.trans (Eventually.of_forall fun s => ?_)⟩
  dsimp only
  rw [hA (s:ℝ) (Ioo_subset_Icc_self s.property)]

include hc in
private theorem stringLevel_injective {a c : ℝ} (ha : a ≠ 0) (hc' : c ≠ 0)
    (he : stringLevel m hm a = stringLevel m hm c) : a = c := by
  unfold stringLevel at he
  have h := mul_left_cancel₀ (varpi_pos m hm hc).ne' he
  have h' := sub_left_inj.mp h
  field_simp [ha,hc'] at h'
  linarith only [h']

private theorem stringEigenRep_add (g h : m.space) (x : ℝ) :
    stringEigenRep m hm hc (g+h) x =
      stringEigenRep m hm hc g x+stringEigenRep m hm hc h x := by
  unfold stringEigenRep kernelEigenRep
  simp only [map_add,← packing_reproducing,inner_add_right,add_div]

private theorem stringEigenRep_smul (r : ℝ) (g : m.space) (x : ℝ) :
    stringEigenRep m hm hc (r • g) x = r*stringEigenRep m hm hc g x := by
  unfold stringEigenRep kernelEigenRep
  simp only [map_smul,← packing_reproducing,real_inner_smul_right,mul_div_assoc]

private theorem stringPrimitive_rep_add {a : ℝ} (ha : a ≠ 0) (g h : m.space)
    (hg : m.kernel g = a • g) (hh : m.kernel h = a • h) (p : ℝ) :
    stringQuantilePrimitive m hm hc (stringEigenRep m hm hc (g+h)) p =
      stringQuantilePrimitive m hm hc (stringEigenRep m hm hc g) p+
        stringQuantilePrimitive m hm hc (stringEigenRep m hm hc h) p := by
  unfold stringQuantilePrimitive
  simp only [stringEigenRep_add]
  exact integral_add
    (freeString_pulledBack_integrable m hm hc (kernelEigen_freeStringMode m hm hc ha hg)).integrableOn
    (freeString_pulledBack_integrable m hm hc (kernelEigen_freeStringMode m hm hc ha hh)).integrableOn

private theorem stringPrimitive_rep_smul (r : ℝ) (g : m.space) (p : ℝ) :
    stringQuantilePrimitive m hm hc (stringEigenRep m hm hc (r • g)) p =
      r*stringQuantilePrimitive m hm hc (stringEigenRep m hm hc g) p := by
  unfold stringQuantilePrimitive
  simp only [stringEigenRep_smul,integral_const_mul]

/-- The packing and bridge eigenspaces at corresponding nonzero levels are
linearly equivalent. The map sends the packing eigenfunction to its
ground-transformed probability primitive divided by the bridge weight. -/
def packingBridgeEigenspaceEquiv {a : ℝ} (ha : a ≠ 0)
    (hτ : stringLevel m hm a ≠ 0) :
    End.eigenspace m.kernel.toLinearMap a ≃ₗ[ℝ]
      End.eigenspace (bridgeIntegralOperator (stringThetaUnit m hm hc)).toLinearMap
        (1/(stringLevel m hm a*halfMeanDistance m hm hc)) := by
  let S := End.eigenspace m.kernel.toLinearMap a
  let θ := stringThetaUnit m hm hc
  let T := bridgeIntegralOperator θ
  let b := halfMeanDistance m hm hc
  let τ := stringLevel m hm a
  let l := 1/(τ*b)
  let V := End.eigenspace T.toLinearMap l
  have hb : b ≠ 0 := (string_halfMeanDistance_pos m hm hc).ne'
  have hl : l ≠ 0 := one_div_ne_zero (mul_ne_zero hτ hb)
  let rep (g : S) := stringEigenRep m hm hc g
  let pRep (g : S) := fun s : UnitPoint => stringQuantilePrimitive m hm hc (rep g) s / bridgeWeight s
  have hK (g : S) : m.kernel g = a • (g:m.space) := End.mem_eigenspace_iff.mp g.property
  have hf (g : S) : FreeStringMode m hm hc τ (rep g) :=
    kernelEigen_freeStringMode m hm hc ha (hK g)
  have hExists (g : S) : ∃ ψ : BridgeL2 θ, (ψ =ᵐ[θ] pRep g) ∧ T ψ = l • ψ :=
    freeString_bridge_eigen_eq m hm hc hτ (hf g)
  let K (g : S) : V :=
    ⟨(hExists g).choose,End.mem_eigenspace_iff.mpr (hExists g).choose_spec.2⟩
  have hRep (g : S) : ((K g : V) : BridgeL2 θ) =ᵐ[θ] pRep g := (hExists g).choose_spec.1
  let Ψ : S →ₗ[ℝ] V := {
    toFun := K
    map_add' := by
      intro g h
      apply Subtype.ext
      change (K (g+h) : BridgeL2 θ) = (K g : BridgeL2 θ)+(K h : BridgeL2 θ)
      apply Lp.ext
      filter_upwards [hRep (g+h),hRep g,hRep h,
        Lp.coeFn_add (K g : BridgeL2 θ) (K h : BridgeL2 θ)] with s hs hg hh hsum
      rw [hs,hsum]
      change pRep (g+h) s = (K g : BridgeL2 θ) s + (K h : BridgeL2 θ) s
      rw [hg,hh]
      unfold pRep rep
      change stringQuantilePrimitive m hm hc (stringEigenRep m hm hc ((g:m.space)+(h:m.space))) s /
        bridgeWeight s = _
      rw [stringPrimitive_rep_add m hm hc ha g h (hK g) (hK h),add_div]
    map_smul' := by
      intro r g
      apply Subtype.ext
      change (K (r • g) : BridgeL2 θ) = r • (K g : BridgeL2 θ)
      apply Lp.ext
      filter_upwards [hRep (r • g),hRep g,Lp.coeFn_smul r (K g : BridgeL2 θ)] with s hs hg hmul
      rw [hs,hmul]
      change pRep (r • g) s = r*(K g : BridgeL2 θ) s
      rw [hg]
      unfold pRep rep
      change stringQuantilePrimitive m hm hc (stringEigenRep m hm hc (r • (g:m.space))) s /
        bridgeWeight s = _
      rw [stringPrimitive_rep_smul,mul_div_assoc]
  }
  apply LinearEquiv.ofBijective Ψ
  constructor
  · apply (injective_iff_map_eq_zero Ψ).2
    intro g hg
    by_contra hne
    have hgn : (g:m.space) ≠ 0 := fun hz => hne (Subtype.ext hz)
    have hfn := stringEigenRep_nonzero m hm hc ha hgn (hK g)
    have hz : (K g : BridgeL2 θ) = 0 := congrArg Subtype.val hg
    exact freeString_bridge_nonzero m hm hc hτ (hf g) hfn (hRep g) hz
  · intro ψ
    by_cases hz : ψ = 0
    · exact ⟨0,(map_zero Ψ).trans hz.symm⟩
    have hψ : T (ψ:BridgeL2 θ) = l • (ψ:BridgeL2 θ) := End.mem_eigenspace_iff.mp ψ.property
    obtain ⟨f,hf,hP⟩ := bridge_freeString m hm hc hl hψ
    have hcorrect : 1/(l*b) = τ := by
      unfold l
      field_simp [hτ,hb]
    rw [hcorrect] at hf
    have hfn : f ≠ 0 := by
      intro h
      apply hz
      apply Subtype.ext
      apply Lp.ext
      have hP' : (ψ : BridgeL2 θ) =ᵐ[θ] (fun _ => 0) := by
        filter_upwards [hP] with s hs
        simpa [h,stringQuantilePrimitive] using hs
      exact hP'.trans (Lp.coeFn_zero ℝ 2 θ).symm
    obtain ⟨c,hc',g,hgn,hKg,hfrep,hLevel⟩ := freeString_nonzero_kernelEigen m hm hc hf hfn
    have he := stringLevel_injective m hm hc ha hc' hLevel
    subst c
    let gg : S := ⟨g,End.mem_eigenspace_iff.mpr hKg⟩
    refine ⟨gg,Subtype.ext (Lp.ext ?_)⟩
    change (K gg : BridgeL2 θ) =ᵐ[θ] (ψ:BridgeL2 θ)
    rw [hfrep] at hP
    exact (hRep gg).trans hP.symm

end
end PersymmetricExtremals.Chains.StringMeasure
