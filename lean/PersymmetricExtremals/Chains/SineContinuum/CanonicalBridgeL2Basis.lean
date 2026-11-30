import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeL2Polynomials
import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeLegendreSpectrum

namespace PersymmetricExtremals.Chains.SineContinuum

open Polynomial StringMeasure MeasureTheory Set
open scoped InnerProductSpace ENNReal

noncomputable section

theorem canonicalBridgeLegendre_orthonormal :
    Orthonormal ℝ (fun n : ℕ => canonicalBridgeLegendreMode (n+1)) := by
  let ν := canonicalBridgeMeasure
  let v (n : ℕ) := canonicalBridgeLegendreMode (n+1)
  have hE (n : ℕ) : bridgeIntegralOperator ν (v n) = canonicalBridgeLevel n • v n :=
    canonicalBridgeLegendreMode_eigen (Nat.succ_pos n)
  rw [orthonormal_iff_ite]
  intro i j
  change ⟪v i,v j⟫_ℝ=(if i=j then 1 else 0)
  split_ifs with h
  · subst j
    rw [real_inner_self_eq_norm_sq,show ‖v i‖=1 from canonicalBridgeLegendreMode_norm (Nat.succ_pos i),one_pow]
  · have he := (bridgeIntegralOperator_positive ν).isSymmetric (v i) (v j)
    change ⟪bridgeIntegralOperator ν (v i),v j⟫_ℝ=⟪v i,bridgeIntegralOperator ν (v j)⟫_ℝ at he
    rw [hE,hE,real_inner_smul_left,real_inner_smul_right] at he
    have hne : canonicalBridgeLevel i-canonicalBridgeLevel j ≠ 0 :=
      sub_ne_zero.mpr (canonicalBridgeLevel_strictAnti.injective.ne h)
    have hz : (canonicalBridgeLevel i-canonicalBridgeLevel j)*⟪v i,v j⟫_ℝ=0 := by
      linear_combination he
    exact (mul_eq_zero.mp hz).resolve_left hne

/-- If an `L²(dp)` vector is orthogonal to the modes, its product with `w`
  is orthogonal to every polynomial, hence vanishes. Positivity of `w`
  on the open interval then gives the complete basis. -/
theorem canonicalBridgeLegendre_orthogonal_eq_bot :
    (Submodule.span ℝ (range (fun n : ℕ => canonicalBridgeLegendreMode (n+1))))ᗮ=⊥ := by
  let ν := canonicalBridgeMeasure
  let v (n : ℕ) := canonicalBridgeLegendreMode (n+1)
  let D (n : ℕ) := (shifted (n+1)).derivative
  let P := canonicalBridgePolynomialL2
  apply eq_bot_iff.mpr
  intro f hf
  have hv (n : ℕ) : ⟪v n,f⟫_ℝ=0 :=
    (Submodule.mem_orthogonal _ _).1 hf (v n) (Submodule.subset_span (mem_range_self n))
  have hw : MemLp (fun s : UnitPoint => bridgeWeight s) ∞ ν := by
    have hc : Continuous fun s : UnitPoint => bridgeWeight s := by unfold bridgeWeight; fun_prop
    apply MemLp.of_bound hc.aestronglyMeasurable 1
    exact ae_of_all _ fun s => by
      rw [Real.norm_of_nonneg (bridgeWeight_pos s.property).le]
      unfold bridgeWeight
      have hs : (s:ℝ)*(1-(s:ℝ))≤1 := by nlinarith only [sq_nonneg ((s:ℝ)-1/2)]
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs
  let g (s : UnitPoint) : ℝ := bridgeWeight s*f s
  have hg : MemLp g 2 ν := hw.fun_mul (Lp.memLp f)
  let G := hg.toLp g
  have hG : G =ᵐ[ν] g := hg.coeFn_toLp
  have hPair (n : ℕ) : ⟪v n,f⟫_ℝ = -canonicalBridgeModeScale (n+1)*⟪P (D n),G⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(canonicalBridgeMode_memLp (n+1)).coeFn_toLp,
      canonicalBridgePolynomialL2_ae (D n),hG] with s hs hp hgs
    change v n s=canonicalBridgeModeValue (n+1) s at hs
    change P (D n) s = (D n).eval (s:ℝ) at hp
    rw [hs,hp,hgs,Real.inner_apply,Real.inner_apply]
    unfold canonicalBridgeModeValue g D
    ring
  have hD (n : ℕ) : ⟪P (D n),G⟫_ℝ=0 := by
    have hpos : 0<canonicalBridgeModeScale (n+1) :=
      Real.sqrt_pos.2 (div_pos (by positivity) (canonicalBridgeDegree_pos (Nat.succ_pos n)))
    exact (mul_eq_zero.mp ((hPair n).symm.trans (hv n))).resolve_left (neg_ne_zero.mpr hpos.ne')
  have hAll (q : Polynomial ℝ) : ⟪P q,G⟫_ℝ=0 := by
    have hq : q ∈ Submodule.span ℝ (range D) := by rw [show Submodule.span ℝ (range D)=⊤ from shifted_derivative_span]; trivial
    induction hq using Submodule.span_induction with
    | mem q hq => obtain ⟨n,rfl⟩ := hq; exact hD n
    | zero => rw [map_zero,inner_zero_left]
    | add a b _ _ ha hb => rw [map_add,inner_add_left,ha,hb,add_zero]
    | smul c q _ hq => rw [map_smul,real_inner_smul_left,hq,mul_zero]
  have hSelf : ⟪G,G⟫_ℝ=0 :=
    canonicalBridgePolynomialL2_dense.induction_on (p := fun z => ⟪z,G⟫_ℝ=0) G
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hAll
  have hz : G=0 := inner_self_eq_zero.mp hSelf
  change f=0
  apply Lp.ext
  filter_upwards [hG,Lp.coeFn_zero ℝ 2 ν] with s hs hzero
  have hs' : bridgeWeight s*f s=0 := by
    change g s=0
    rwa [← hs,hz]
  exact (mul_eq_zero.mp hs').resolve_left (bridgeWeight_pos s.property).ne' |>.trans hzero.symm

/-- The complete normalized Legendre-derivative basis of the open interval. -/
def canonicalBridgeLegendreBasis : HilbertBasis ℕ ℝ (BridgeL2 canonicalBridgeMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot canonicalBridgeLegendre_orthonormal canonicalBridgeLegendre_orthogonal_eq_bot

theorem canonicalBridgeLegendreBasis_apply (n : ℕ) :
    canonicalBridgeLegendreBasis n=canonicalBridgeLegendreMode (n+1) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) n

end
end PersymmetricExtremals.Chains.SineContinuum
