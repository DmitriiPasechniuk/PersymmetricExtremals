import PersymmetricExtremals.Chains.SineContinuum.SpatialEnergyLinearization
import PersymmetricExtremals.Chains.SineContinuum.SpatialLogConvex
import PersymmetricExtremals.Chains.SineContinuum.SpatialMidpointRational

namespace PersymmetricExtremals.Chains.SineContinuum

open StringMeasure MeasureTheory Real Set

noncomputable section

private theorem stabilityWeight_le_half (p : UnitPoint) : bridgeWeight p≤1/2 := by
  rw [bridgeWeight,← sqrt_sq (by norm_num : (0:ℝ)≤1/2)]
  exact sqrt_le_sqrt (by nlinarith only [sq_nonneg ((p:ℝ)-1/2)])

/-- Uniform bound on the elementary cubic that multiplies `w` in §5.3. -/
theorem spatialStability_scalar_cubic {z : ℝ} (hz : z ∈ Icc 0 (1/4)) :
    (8/11-z)*sqrt z<6/25 := by
  let t := sqrt z
  have ht : 0≤t := sqrt_nonneg _
  have ht' : t≤1/2 := by
    rw [← sqrt_sq (by norm_num : (0:ℝ)≤1/2)]
    exact sqrt_le_sqrt (hz.2.trans_eq (by norm_num))
  have hz' : t^2=z := sq_sqrt hz.1
  change (8/11-z)*t<6/25
  rw [← hz']
  have h := mul_nonneg (sq_nonneg (t-49/100)) (show 0≤t+2*(49/100) by linarith only [ht])
  nlinarith only [h,ht,ht']

theorem spatialStability_low_mode_polynomial (p : UnitPoint) :
    let w := bridgeWeight p
    (21/500:ℝ)*(15/8)*6*w^2+(1/250:ℝ)*(19/9)*30*w^2*(1-4*w^2)≤w^2*(8/11-w^2) ∧
      w^2*(8/11-w^2)≤(6/25)*w := by
  intro w
  have hw : 0≤w := (bridgeWeight_pos p.property).le
  have hw' : w≤1/2 := stabilityWeight_le_half p
  have hsq : w^2∈Icc (0:ℝ) (1/4) :=
    ⟨sq_nonneg _, (pow_le_pow_left₀ hw hw' 2).trans_eq (by norm_num)⟩
  have hS := spatialStability_scalar_cubic hsq
  rw [sqrt_sq hw] at hS
  refine ⟨?_,?_⟩
  · nlinarith only [sq_nonneg w,sq_nonneg (w^2)]
  · have h := mul_le_mul_of_nonneg_right hS.le hw
    nlinarith only [h]

theorem spatialZ_ge_seven_sixths (p : UnitPoint) : (7/6)*bridgeWeight p≤spatialZ p := by
  have hF := spatialHypergeometric_midpoint_lower p.property
  have hM := spatial_midpoint_rational.2.1.trans_le spatial_midpoint_rational.2.2
  have hM' : (7/6:ℝ) ≤ (π/4*hypergeometricF (1/2)^2)^2 := by
    convert hM.le using 1
    ring
  have hC : (π/4*hypergeometricF (1/2)^2)^2 ≤
      (π/4*hypergeometricF p*hypergeometricF (1-p))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hF (by positivity : 0≤π/4)
  rw [spatialZ,spatialCanonicalDiagonal,mul_comm]
  exact mul_le_mul_of_nonneg_left (hM'.trans hC) (bridgeWeight_pos p.property).le

/-- The second-order term provides the exact weighted Hellinger margin
  and the correction in `sup Z`, for any probability measure. -/
theorem spatialStability_hellinger_lower (θ : Measure UnitPoint) [IsProbabilityMeasure θ] :
    let H := bridgeHellinger θ canonicalBridgeMeasure
    let C := spatialHellingerConstant θ
    let q := max (C-2) 0
    let Zsup := sSup (range spatialZ)
    (∫ s, spatialZ s/2-C/8*spatialQuadraticProfile s ∂H) ≥
      (∫ s, spatialZ s/2-C/8*spatialZ s ∂H) ∧
    (∫ s, spatialZ s/2-C/8*spatialZ s ∂H) ≥
      (∫ s, (1/4:ℝ)*spatialZ s-q/8*spatialZ s ∂H) ∧
    (∫ s, (1/4:ℝ)*spatialZ s-q/8*spatialZ s ∂H) ≥
      (7/24:ℝ)*(∫ s : UnitPoint, bridgeWeight s ∂H)-q/4*Zsup := by
  intro H C q Zsup
  have hC : 0≤C := by unfold C spatialHellingerConstant; positivity
  have hq : 0≤q := le_max_right _ _
  have hZ : Integrable spatialZ H := spatialZ_integrable H
  have hB : Integrable spatialQuadraticProfile H := spatialQuadraticProfile_integrable H
  have hW : Integrable (fun s : UnitPoint => bridgeWeight s) H := by
    have hm : Continuous (fun s : UnitPoint => bridgeWeight s) := by unfold bridgeWeight; fun_prop
    apply (integrable_const (μ := H) (1/2:ℝ)).mono' hm.aestronglyMeasurable
    exact ae_of_all _ fun s => by
      rw [Real.norm_of_nonneg (bridgeWeight_pos s.property).le]
      exact stabilityWeight_le_half s
  have hM (s : UnitPoint) : spatialQuadraticProfile s≤spatialZ s :=
    (spatialQuadraticProfile_le_ZOne s).trans (spatialZOne_le_Z s)
  have hZ₀ (s : UnitPoint) : 0≤spatialZ s :=
    (mul_nonneg (by norm_num : (0:ℝ)≤7/6) (bridgeWeight_pos s.property).le).trans
      (spatialZ_ge_seven_sixths s)
  have hFirst (s : UnitPoint) : spatialZ s/2-C/8*spatialZ s ≤ spatialZ s/2-C/8*spatialQuadraticProfile s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left (hM s) (by positivity : 0≤C/8)) _
  have hSecond (s : UnitPoint) : (1/4:ℝ)*spatialZ s-q/8*spatialZ s ≤ spatialZ s/2-C/8*spatialZ s := by
    have h₂ : C-2≤q := le_max_left _ _
    have h₃ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ)≤8)) (hZ₀ s)
    linarith only [h₃]
  have hZmax : BddAbove (range spatialZ) := by
    obtain ⟨m,hm⟩ := spatialZ_bound
    exact ⟨m,by rintro _ ⟨p,rfl⟩; exact (le_norm_self _).trans (hm p)⟩
  have hZle (s : UnitPoint) : spatialZ s≤Zsup := le_csSup hZmax (mem_range_self s)
  have hZsup : 0≤Zsup := by
    let p : UnitPoint := ⟨1/2,by constructor <;> norm_num⟩
    exact (hZ₀ p).trans (hZle p)
  have hUpper : (∫ s, spatialZ s ∂H)≤2*Zsup := by
    calc
      _ ≤ ∫ _s, Zsup ∂H := integral_mono hZ (integrable_const _) hZle
      _ = H.real univ*Zsup := by rw [integral_const,smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (bridgeHellinger_total θ canonicalBridgeMeasure).2 hZsup
  have hLower : (7/6:ℝ)*(∫ s : UnitPoint, bridgeWeight s ∂H)≤∫ s, spatialZ s ∂H := by
    rw [← integral_const_mul]
    exact integral_mono (hW.const_mul _) hZ spatialZ_ge_seven_sixths
  have hMid : Integrable (fun s => spatialZ s/2-C/8*spatialZ s) H :=
    (hZ.div_const _).sub (hZ.const_mul _)
  refine ⟨integral_mono hMid ((hZ.div_const _).sub (hB.const_mul _)) hFirst,
    integral_mono ((hZ.const_mul _).sub (hZ.const_mul _)) hMid hSecond,?_⟩
  rw [integral_sub (hZ.const_mul _) (hZ.const_mul _),integral_const_mul,integral_const_mul]
  have hUpper' := mul_le_mul_of_nonneg_left hUpper (by positivity : 0≤q/8)
  linarith only [hLower,hUpper']

end
end PersymmetricExtremals.Chains.SineContinuum
