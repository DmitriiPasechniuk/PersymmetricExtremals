import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeCovarianceModes
import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeLegendreSpectrum
import Mathlib.MeasureTheory.Measure.OpenPos

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum StringMeasure MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

/-- The canonical sampling map has trivial kernel because evaluation is
  continuous and Lebesgue measure has full support on the open interval. -/
theorem canonicalBridgeSampling_injective : Function.Injective (bridgeSampling canonicalBridgeMeasure) := by
  let ν := canonicalBridgeMeasure
  have : ν.IsOpenPosMeasure := Measure.IsOpenPosMeasure.comap volume
    (isOpen_Ioo (a := (0:ℝ)) (b := 1)).isOpenEmbedding_subtypeVal
  apply (injective_iff_map_eq_zero _).2
  intro f hf
  have hf' : bridgeSampling ν f = 0 := hf
  have hz : (bridgeSampling ν f : UnitPoint → ℝ) =ᵐ[ν] (fun _ => (0:ℝ)) := by
    rw [hf']
    exact Lp.coeFn_zero ℝ 2 ν
  have hae := (bridgeSampling_values ν f).symm.trans hz
  have hc : Continuous (fun s : UnitPoint => f s) := by
    simp only [bridgeSpace_apply]
    exact bridgeRepresenter_continuous.inner continuous_const
  have he := Measure.eq_of_ae_eq hae hc continuous_const
  apply RKHS.ext
  intro s
  exact (congrFun he s).trans (congrFun (RKHS.coe_zero (𝕜 := ℝ) (X := UnitPoint) (V := ℝ) (H := bridgeSpace)) s).symm

/-- The normalized covariance eigenvectors at the positive levels are orthonormal. -/
theorem canonicalBridgeCovarianceMode_orthonormal :
    Orthonormal ℝ (fun n : ℕ => canonicalBridgeCovarianceMode (n+1)) := by
  have hE (n : ℕ) : bridgeCovariance canonicalBridgeMeasure (canonicalBridgeCovarianceMode (n+1)) =
      canonicalBridgeLevel n • canonicalBridgeCovarianceMode (n+1) :=
    canonicalBridgeCovarianceMode_eigen (Nat.succ_pos n)
  rw [orthonormal_iff_ite]
  intro i j
  split_ifs with h
  · subst j
    rw [real_inner_self_eq_norm_sq,canonicalBridgeCovarianceMode_norm (Nat.succ_pos i),one_pow]
  · have he := (bridgeCovariance_positive canonicalBridgeMeasure).isSymmetric
      (canonicalBridgeCovarianceMode (i+1)) (canonicalBridgeCovarianceMode (j+1))
    change ⟪bridgeCovariance canonicalBridgeMeasure (canonicalBridgeCovarianceMode (i+1)),
      canonicalBridgeCovarianceMode (j+1)⟫_ℝ=⟪canonicalBridgeCovarianceMode (i+1),
      bridgeCovariance canonicalBridgeMeasure (canonicalBridgeCovarianceMode (j+1))⟫_ℝ at he
    rw [hE,hE,
      real_inner_smul_left (canonicalBridgeCovarianceMode (i+1)) (canonicalBridgeCovarianceMode (j+1))
        (canonicalBridgeLevel i),
      real_inner_smul_right (canonicalBridgeCovarianceMode (i+1)) (canonicalBridgeCovarianceMode (j+1))
        (canonicalBridgeLevel j)] at he
    have hne : canonicalBridgeLevel i-canonicalBridgeLevel j ≠ 0 :=
      sub_ne_zero.mpr (canonicalBridgeLevel_strictAnti.injective.ne h)
    have hz : (canonicalBridgeLevel i-canonicalBridgeLevel j)*
        ⟪canonicalBridgeCovarianceMode (i+1),canonicalBridgeCovarianceMode (j+1)⟫_ℝ=0 := by
      linear_combination he
    exact (mul_eq_zero.mp hz).resolve_left hne

/-- Every nonzero vector in an orthonormal extension would contribute positive
  covariance trace, which is exhausted by the named modes. -/
theorem canonicalBridgeCovarianceMode_dense :
    (Submodule.span ℝ (range (fun n : ℕ => canonicalBridgeCovarianceMode (n+1)))).topologicalClosure=⊤ := by
  classical
  let Ψ (n : ℕ) := canonicalBridgeCovarianceMode (n+1)
  let θ := canonicalBridgeMeasure
  let T := bridgeCovariance θ
  have hO : Orthonormal ℝ Ψ := canonicalBridgeCovarianceMode_orthonormal
  obtain ⟨w,B,hw,hB⟩ := hO.toSubtypeRange.exists_hilbertBasis_extension
  let i (n : ℕ) : w := ⟨Ψ n,hw (mem_range_self n)⟩
  have hBΨ (n : ℕ) : B (i n) = Ψ n := congrFun hB (i n)
  have hInj : Function.Injective i := fun _ _ he => hO.linearIndependent.injective (congrArg Subtype.val he)
  let e : ℕ ↪ w := ⟨i,hInj⟩
  let d (x : w) := ⟪B x,T (B x)⟫_ℝ
  have hTrace : HasSum d 1 := bridgeCovariance_hasSum_trace θ B
  have hPos (x : w) : 0<d x := by
    change 0<⟪B x,T (B x)⟫_ℝ
    unfold T bridgeCovariance
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq]
    have hx : B x ≠ 0 := B.orthonormal.ne_zero x
    have hv : bridgeSampling θ (B x) ≠ 0 := (canonicalBridgeSampling_injective.ne hx).trans_eq (map_zero _)
    positivity
  have hLevel (n : ℕ) : d (i n)=canonicalBridgeLevel n := by
    unfold d
    rw [hBΨ]
    rw [show T (Ψ n)=canonicalBridgeLevel n • Ψ n from canonicalBridgeCovarianceMode_eigen (Nat.succ_pos n),
      real_inner_smul_right (Ψ n) (Ψ n) (canonicalBridgeLevel n),
      real_inner_self_eq_norm_sq,hO.norm_eq_one,one_pow,mul_one]
  have hAll (x : w) : ∃ n, i n=x := by
    by_contra hx
    obtain ⟨N,hN⟩ := exists_nat_gt (d x)⁻¹
    have hNot : x ∉ (Finset.range N).map e := by
      intro hm
      obtain ⟨n,_,hn⟩ := Finset.mem_map.1 hm
      exact hx ⟨n,hn⟩
    have hS := hTrace.summable.sum_le_tsum (insert x ((Finset.range N).map e))
      (fun y _ => (hPos y).le)
    rw [Finset.sum_insert hNot,Finset.sum_map,hTrace.tsum_eq] at hS
    change d x+(∑ n ∈ Finset.range N,d (i n))≤1 at hS
    simp only [hLevel,canonicalBridgeLevel_partial_sum] at hS
    have hL := mul_lt_mul_of_pos_right hN (hPos x)
    rw [inv_mul_cancel₀ (hPos x).ne'] at hL
    have hR : 1/((N:ℝ)+1)<d x := by
      apply (div_lt_iff₀ (by positivity)).2
      calc
        1<(N:ℝ)*d x := hL
        _≤d x*((N:ℝ)+1) := by nlinarith only [(hPos x).le]
    linarith only [hS,hR]
  have hRange : range B=range Ψ := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨n,rfl⟩ := hAll x
      exact ⟨n,(hBΨ n).symm⟩
    · rintro ⟨n,rfl⟩
      exact ⟨i n,hBΨ n⟩
  change (Submodule.span ℝ (range Ψ)).topologicalClosure=⊤
  rw [← hRange]
  exact B.dense_span

/-- A Hilbert basis of the canonical RKHS, in printed degree order. -/
def canonicalBridgeCovarianceBasis : HilbertBasis ℕ ℝ bridgeSpace :=
  HilbertBasis.mk canonicalBridgeCovarianceMode_orthonormal
    (by rw [canonicalBridgeCovarianceMode_dense])

theorem canonicalBridgeCovarianceBasis_apply (n : ℕ) :
    canonicalBridgeCovarianceBasis n = canonicalBridgeCovarianceMode (n+1) :=
  congrFun (HilbertBasis.coe_mk _ _) n

/-- The pointwise nonnegative spectral masses sum to one, by Parseval on `kₛ`. -/
theorem canonicalBridgeModeValue_hasSum (s : UnitPoint) :
    HasSum (fun n : ℕ => canonicalBridgeLevel n*canonicalBridgeModeValue (n+1) s ^ 2) 1 := by
  have h := canonicalBridgeCovarianceBasis.hasSum_inner_mul_inner (bridgeRepresenter s) (bridgeRepresenter s)
  rw [real_inner_self_eq_norm_sq,bridgeRepresenter_norm,one_pow] at h
  convert h using 1
  ext n
  rw [canonicalBridgeCovarianceBasis_apply,real_inner_comm (bridgeRepresenter s) (canonicalBridgeCovarianceMode (n+1)),
    ← bridgeSpace_apply,canonicalBridgeCovarianceMode_value (Nat.succ_pos n),
    ← pow_two,mul_pow,canonicalBridgeSigma_sq (Nat.succ_pos n)]
  rfl

end
end PersymmetricExtremals.Chains.SineContinuum
