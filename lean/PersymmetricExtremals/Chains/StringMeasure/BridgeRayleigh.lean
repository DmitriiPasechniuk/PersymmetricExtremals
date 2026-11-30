import PersymmetricExtremals.Chains.StringMeasure.CutFunctional
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace PersymmetricExtremals.Chains.StringMeasure

open MeasureTheory Set Filter
open scoped InnerProductSpace

noncomputable section

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

private def bridgeShiftVector (h : ℝ) (x : BridgeL2 θ) : WithLp 2 (BridgeL2 θ × bridgeSpace) :=
  WithLp.toLp 2 (x, Real.sqrt h • (bridgeSampling θ).adjoint x)

private theorem bridgeShiftVector_inner {h : ℝ} (hh : 0 ≤ h) (x y : BridgeL2 θ) :
    ⟪bridgeShiftVector θ h x, bridgeShiftVector θ h y⟫_ℝ = ⟪x, bridgeShift θ h y⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  change ⟪x,y⟫_ℝ+⟪Real.sqrt h • (bridgeSampling θ).adjoint x,
    Real.sqrt h • (bridgeSampling θ).adjoint y⟫_ℝ =
    ⟪x,y+h • bridgeIntegralOperator θ y⟫_ℝ
  let A := bridgeSampling θ
  let a : bridgeSpace := A.adjoint x
  let b : bridgeSpace := A.adjoint y
  let c := Real.sqrt h
  have ha := real_inner_smul_left a (c • b) c
  have hb := real_inner_smul_right a b c
  change ⟪x,y⟫_ℝ+⟪c • a,c • b⟫_ℝ = ⟪x,y+h • bridgeIntegralOperator θ y⟫_ℝ
  rw [ha,hb,← mul_assoc,← pow_two,show c^2 = h from Real.sq_sqrt hh,
    inner_add_right,real_inner_smul_right]
  change _ + h*⟪A.adjoint x,A.adjoint y⟫_ℝ = _ + h*⟪x,A (A.adjoint y)⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_left]

theorem bridgeCut_ne_zero (p : UnitPoint) : bridgeCut θ p ≠ 0 := by
  have hN (s : UnitPoint) : bridgeTest p s ≠ 0 := by
    have hw := (bridgeWeight_pos s.property).ne'
    unfold bridgeTest
    simp only [indicator_apply,mem_Iio]
    split_ifs with h
    · exact div_ne_zero (sub_ne_zero.mpr s.property.2.ne) hw
    · exact div_ne_zero (sub_ne_zero.mpr s.property.1.ne') hw
  intro h
  have hr := (bridgeCut_memLp θ p).coeFn_toLp
  change bridgeCut θ p =ᵐ[θ] fun s => bridgeTest p s at hr
  rw [h] at hr
  have he : ∀ᵐ s ∂θ, False := by
    filter_upwards [hr,Lp.coeFn_zero (α := UnitPoint) (E := ℝ) (p := 2) (μ := θ)] with s hs hz
    exact hN s (hs.symm.trans hz)
  obtain ⟨_, hFalse⟩ := he.exists
  exact hFalse

theorem bridgeRayleigh_greatest {h : ℝ} (hh : 0 ≤ h) {u : BridgeL2 θ} (hu : u ≠ 0) :
    IsGreatest ((fun f : BridgeL2 θ => ⟪u,f⟫_ℝ^2/⟪f,bridgeShift θ h f⟫_ℝ) ''
      {f | f ≠ 0}) ⟪u,bridgeInverse θ h u⟫_ℝ := by
  let A := bridgeShift θ h
  let v := bridgeInverse θ h u
  let E := bridgeShiftVector θ h
  have hv : A v = u := bridgeShift_inverse_apply θ hh u
  have hv₀ : v ≠ 0 := by
    intro hz
    exact hu (by rw [← hv,hz,map_zero])
  have hQ (x : BridgeL2 θ) : ⟪x,A x⟫_ℝ = ‖E x‖^2 := by
    rw [← bridgeShiftVector_inner θ hh,real_inner_self_eq_norm_sq]
  have hP {x : BridgeL2 θ} (hx : x ≠ 0) : 0 < ⟪x,A x⟫_ℝ := by
    rw [hQ]
    apply sq_pos_of_pos
    apply norm_pos_iff.2
    intro he
    apply hx
    exact congrArg (fun q => (WithLp.ofLp q).1) he
  have hVu : ⟪u,v⟫_ℝ = ⟪v,A v⟫_ℝ := by rw [hv, real_inner_comm]
  constructor
  · refine ⟨v,hv₀,?_⟩
    change ⟪u,v⟫_ℝ^2/⟪v,A v⟫_ℝ = ⟪u,v⟫_ℝ
    rw [hVu,pow_two,mul_div_cancel_right₀ _ (hP hv₀).ne']
  · rintro r ⟨x,hx,rfl⟩
    change ⟪u,x⟫_ℝ^2/⟪x,A x⟫_ℝ ≤ ⟪u,v⟫_ℝ
    apply (div_le_iff₀ (hP hx)).2
    have hI : ⟪u,x⟫_ℝ = ⟪E x,E v⟫_ℝ := by
      rw [bridgeShiftVector_inner θ hh,hv,real_inner_comm]
    have H := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) (E x) (E v)) 2
    change ‖⟪E x,E v⟫_ℝ‖^2 ≤ (‖E x‖*‖E v‖)^2 at H
    rw [Real.norm_eq_abs,sq_abs,mul_pow,← hQ x,← hQ v] at H
    rw [hI,hVu,mul_comm ⟪v,A v⟫_ℝ]
    exact H

end
end PersymmetricExtremals.Chains.StringMeasure
