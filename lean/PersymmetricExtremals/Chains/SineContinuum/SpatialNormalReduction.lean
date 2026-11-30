import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalWronskianSum
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalSpectralWeights
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalModeIntegrals
import PersymmetricExtremals.Chains.SineContinuum.SpatialLinearizationProfiles

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory StringMeasure

noncomputable section

private theorem spatialNormalOperator_const_mul (c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    spatialNormalModeOperator (fun p => c*f p) s=c*spatialNormalModeOperator f s := by
  unfold spatialNormalModeOperator
  simp_rw [mul_assoc,integral_const_mul]
  ring

/-- Applying the normal integral operator to the summed mode input. -/
theorem spatialNormal_mode_operator_hasSum
    (hXi : Summable (fun j => |profileXi j|/profileFrequency j))
    (hProfile : ∀ p∈Ioo (0:ℝ) 1, HasSum (fun j => spatialNormalProfileSummand j p)
      (π*spatialWeight p*(spatialNormalProduct p)^2))
    {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    HasSum (fun j => profileXi j/(profileFrequency j)^3*spatialNormalModeOperator (spatialNormalModeInput j) s)
      ((16/3)*spatialNormalModeOperator spatialZOne s) := by
  let f (j : ℕ) (p : ℝ) := profileXi j/(profileFrequency j)^3*spatialNormalModeInput j p
  have hM := spatialNormalModeOperator_hasSum s hs f (fun j => 2*(|profileXi j|/profileFrequency j))
    (hXi.mul_left 2) (fun j => (spatialNormal_mode_input_continuousOn j).const_mul _)
    (fun j p hp => spatialNormal_mode_input_summand_bound j hp)
  have hTerm (j : ℕ) : spatialNormalModeOperator (f j) s=
      profileXi j/(profileFrequency j)^3*spatialNormalModeOperator (spatialNormalModeInput j) s :=
    spatialNormalOperator_const_mul _ _ _
  have hS (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) : (∑' j, f j p)=(16/3)*spatialZOne p :=
    (spatialNormal_mode_input_hasSum hXi hProfile hp).tsum_eq
  have hValue : spatialNormalModeOperator (fun p => ∑' j, f j p) s=
      spatialNormalModeOperator (fun p => (16/3)*spatialZOne p) s := by
    unfold spatialNormalModeOperator
    have hL : (∫ p in Ioo (0:ℝ) s, (∑' j, f j p)*(hypergeometricF p)^2)=
        ∫ p in Ioo (0:ℝ) s, ((16/3)*spatialZOne p)*(hypergeometricF p)^2 := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro p hp
      dsimp only
      rw [hS p ⟨hp.1,hp.2.trans hs.2⟩]
    have hR : (∫ p in Ioo s 1, (∑' j, f j p)*(spatialNormalF₂ p)^2)=
        ∫ p in Ioo s 1, ((16/3)*spatialZOne p)*(spatialNormalF₂ p)^2 := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro p hp
      dsimp only
      rw [hS p ⟨hs.1.trans hp.1,hp.2⟩]
    rw [hL,hR]
  simp_rw [hTerm] at hM
  rw [hValue,spatialNormalOperator_const_mul] at hM
  exact hM

/-- The derivative series obtained from the single-mode formula and the summed Wronskians. -/
theorem spatialNormal_mode_derivative_hasSum
    (hXi : Summable (fun j => |profileXi j|/profileFrequency j))
    (hProfile : ∀ p∈Ioo (0:ℝ) 1, HasSum (fun j => spatialNormalProfileSummand j p)
      (π*spatialWeight p*(spatialNormalProduct p)^2))
    {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    HasSum (fun j => profileXi j/(profileFrequency j)^3*(deriv (legendreValue j) s)^2)
      ((16*π/3)*spatialNormalModeOperator spatialZOne s-(π/3)*(spatialNormalProduct s)^2/spatialWeight s) := by
  let w := spatialWeight s
  let F := spatialNormalProduct s
  let W₁ (j : ℕ) := spatialNormalWronskian hypergeometricF j s
  let W₂ (j : ℕ) := spatialNormalWronskian spatialNormalF₂ j s
  let b (j : ℕ) := profileXi j/(profileFrequency j)^3
  have hw : w≠0 := (bridgeWeight_pos hs).ne'
  have hF : F≠0 := by linarith [spatialNormalProduct_ge_one hs]
  have ht := spatialNormal_mode_operator_hasSum hXi hProfile hs
  have hW := spatialNormal_wronskian_hasSum hXi hProfile hs
  have h := (ht.mul_left π).add ((hW.div_const (w^4)).div_const F)
  have hTerm (j : ℕ) : b j*(deriv (legendreValue j) s)^2 =
      π*(b j*spatialNormalModeOperator (spatialNormalModeInput j) s)+
        (((b j*w^4)*W₁ j)*W₂ j)/(w^4)/F := by
    have he := spatialNormal_mode_identity j hs
    change π*spatialNormalModeOperator (spatialNormalModeInput j) s=
      (deriv (legendreValue j) s)^2-W₁ j*W₂ j/F at he
    calc
      _ = b j*(π*spatialNormalModeOperator (spatialNormalModeInput j) s+W₁ j*W₂ j/F) := by rw [he]; ring
      _ = _ := by field_simp [hw,hF]
  change HasSum (fun j => b j*(deriv (legendreValue j) s)^2) _
  simp_rw [hTerm]
  convert h using 1
  change (16*π/3)*spatialNormalModeOperator spatialZOne s-(π/3)*F^2/w=
    π*((16/3)*spatialNormalModeOperator spatialZOne s)+ (-(π/3)*(w*F)^3)/(w^4)/F
  field_simp [hw,hF]
  ring

/-- The normal expansion on the canonical measure side. -/
theorem spatialNormal_spectral_hasSum
    (hXi : Summable (fun j => |profileXi j|/profileFrequency j))
    (hProfile : ∀ p∈Ioo (0:ℝ) 1, HasSum (fun j => spatialNormalProfileSummand j p)
      (π*spatialWeight p*(spatialNormalProduct p)^2)) (s : UnitPoint) :
    HasSum (fun n => profileOmega (n+1)*canonicalBridgeLevel n*canonicalBridgeModeValue (n+1) s^2)
      (spatialNormal s) := by
  let w := spatialWeight s
  let F := spatialNormalProduct s
  let u (j : ℕ) := profileXi j/(profileFrequency j)^3*(deriv (legendreValue j) s)^2
  let S := (16*π/3)*spatialNormalModeOperator spatialZOne s-(π/3)*F^2/w
  have h₀ : u 0=0 := by simp [u]
  have hU : HasSum u S := spatialNormal_mode_derivative_hasSum hXi hProfile s.property
  have hTail : HasSum (fun n => u (n+1)) S := by
    simpa only [Finset.sum_range_one,h₀,sub_zero] using (hasSum_nat_add_iff' 1).2 hU
  have hTerm (n : ℕ) : profileOmega (n+1)*canonicalBridgeLevel n*canonicalBridgeModeValue (n+1) s^2 =
      (-(3*π/32)*w^2)*u (n+1) := by
    unfold profileOmega
    calc
      _ = (-(3*π/64)*profileXi (n+1))*(profileKappa (n+1)*canonicalBridgeLevel n*canonicalBridgeModeValue (n+1) s^2) := by ring
      _ = _ := by
        rw [spatialNormal_kappa_mode_mass,show bridgeWeight s=spatialWeight s from rfl]
        dsimp only [u,w]
        ring
  simp_rw [hTerm]
  convert hTail.mul_left (-(3*π/32)*w^2) using 1
  unfold spatialNormal
  rw [spatialNormal_B_formula,spatialNormal_Z_formula]
  dsimp only [S,w,F,spatialNormalProduct]
  have hw : spatialWeight s≠0 := (bridgeWeight_pos s.property).ne'
  field_simp [hw]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
