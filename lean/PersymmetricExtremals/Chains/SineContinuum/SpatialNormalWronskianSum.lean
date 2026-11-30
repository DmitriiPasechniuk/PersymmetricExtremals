import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalModeUniform
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalWeightIntegral
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalTermwise

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory

noncomputable section

/-- The Legendre profile summand in the parameter coordinate. -/
def spatialNormalProfileSummand (j : ℕ) (p : ℝ) : ℝ :=
  profileXi j/profileFrequency j*(legendreValue j p)^2

theorem spatialNormalProfileSummand_bound (j : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    ‖spatialNormalProfileSummand j p‖≤|profileXi j|/profileFrequency j := by
  have hn : 0<profileFrequency j := by unfold profileFrequency; positivity
  have hL := spatialNormal_legendre_norm_le_one j (Ioo_subset_Icc_self hp)
  unfold spatialNormalProfileSummand
  rw [norm_mul,norm_div,Real.norm_eq_abs (profileXi j),Real.norm_of_nonneg hn.le,norm_pow]
  exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hn.le)
    (pow_le_one₀ (norm_nonneg _) hL)

/-- Convert the angular form of the concrete profile expansion to the parameter coordinate. -/
theorem spatialNormal_profile_parameter_hasSum
    (hProfile : ∀ t∈Ioo (0:ℝ) 1,
      HasSum (fun j => sin (π*t)*(2*profileXi j/(π*profileFrequency j))*
        legendre j (cos (π*t))^2) ((sineDensity t)^2))
    {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasSum (fun j => spatialNormalProfileSummand j p) (π*spatialWeight p*(spatialNormalProduct p)^2) := by
  let t := arccos (1-2*p)/π
  have hlt : (1-2*p:ℝ)<1 := by linarith [hp.1]
  have hgt : (-1:ℝ)<1-2*p := by linarith [hp.2]
  have ht : t∈Ioo (0:ℝ) 1 :=
    ⟨div_pos (arccos_pos.2 hlt) pi_pos, (div_lt_one₀ pi_pos).2 (arccos_lt_pi.2 hgt)⟩
  have hθ : π*t=arccos (1-2*p) := by dsimp only [t]; field_simp [pi_ne_zero]
  have hCos : cos (π*t)=1-2*p := by rw [hθ,cos_arccos hgt.le hlt.le]
  have hw : 0<spatialWeight p := by unfold spatialWeight; exact sqrt_pos.2 (mul_pos hp.1 (sub_pos.mpr hp.2))
  have hSin : sin (π*t)=2*spatialWeight p := by
    have hW : spatialWeight p^2=p*(1-p) := sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
    have he : 1-(1-2*p)^2=(2*spatialWeight p)^2 := by rw [mul_pow,hW]; ring
    rw [hθ,sin_arccos,he,sqrt_sq (by positivity)]
  have hPar : sineParameter t=p := by
    rw [sineParameter,sin_sq_eq_half_sub,show 2*(π*t/2)=π*t by ring,hCos]
    ring
  have hDensity : sineDensity t=2*spatialWeight p*spatialNormalProduct p := by
    rw [sineDensity,hPar,hSin]
    dsimp only [spatialNormalProduct,spatialNormalF₂]
    ring
  let d := 4*spatialWeight p/π
  have hd : 0<d := by dsimp only [d]; positivity
  apply (hasSum_mul_left_iff hd.ne').1
  have hS := hProfile t ht
  rw [hDensity] at hS
  simp_rw [hSin,hCos,← spatialNormal_Legendre_parameter] at hS
  convert hS using 1
  · funext j
    unfold d spatialNormalProfileSummand
    have hj : profileFrequency j≠0 := by unfold profileFrequency; positivity
    field_simp [pi_ne_zero,hj]
    ring
  · unfold d
    field_simp [pi_ne_zero]
    ring

/-- Sum the exact Wronskian representation with the concrete profile expansion as input. -/
theorem spatialNormal_wronskian_hasSum
    (hXi : Summable (fun j => |profileXi j|/profileFrequency j))
    (hProfile : ∀ p∈Ioo (0:ℝ) 1, HasSum (fun j => spatialNormalProfileSummand j p)
      (π*spatialWeight p*(spatialNormalProduct p)^2))
    {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    HasSum (fun j => profileXi j/(profileFrequency j)^3*spatialWeight s^4*
      spatialNormalWronskian hypergeometricF j s*spatialNormalWronskian spatialNormalF₂ j s)
      (-(π/3)*(spatialWeight s*spatialNormalProduct s)^3) := by
  let F := spatialNormalProduct
  let J := spatialNormalSummationWeight
  let G (p : ℝ) := spatialWeight p*F p
  let C (p : ℝ) := deriv J p/F p
  let f := spatialNormalProfileSummand
  let fLimit (p : ℝ) := π*spatialWeight p*(F p)^2
  have hC : IntegrableOn C (Ioo (0:ℝ) s) volume :=
    spatialNormalSummationWeight_derivative_integrable.mono_set (Ioo_subset_Ioo_right hs.2.le)
  have hCont (j : ℕ) : Continuous (f j) := by
    have hL : Continuous (legendreValue j) := (shifted j).continuous
    exact (hL.pow 2).const_mul _
  have hS := spatialNormal_hasSum_weighted_integral (μ := volume.restrict (Ioo (0:ℝ) s))
    f C (fun j => |profileXi j|/profileFrequency j) hC hXi
    (fun j => (hCont j).aestronglyMeasurable)
    (fun j => (ae_restrict_mem measurableSet_Ioo).mono fun _ hp =>
      spatialNormalProfileSummand_bound j ⟨hp.1,hp.2.trans hs.2⟩)
  have he : (∫ p in Ioo (0:ℝ) s, (∑' j, f j p)*C p)=(2*π/3)*(G s)^3 := by
    have hi : (∫ p in Ioo (0:ℝ) s, (∑' j, f j p)*C p) =
        π*(∫ p in Ioo (0:ℝ) s, deriv J p*G p) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro p hp
      have hp' : p∈Ioo (0:ℝ) 1 := ⟨hp.1,hp.2.trans hs.2⟩
      have hF : F p≠0 := by linarith [spatialNormalProduct_ge_one hp']
      have h : (∑' j, f j p)=fLimit p := (hProfile p hp').tsum_eq
      change (∑' j, f j p)*C p=π*(deriv J p*G p)
      rw [h]
      dsimp only [C,G,fLimit]
      field_simp [hF]
    rw [hi,(spatialNormal_weighted_integral hs).2]
    dsimp only [G,F,J]
    ring
  have hInt (j : ℕ) : (∫ p in Ioo (0:ℝ) s, f j p*C p) =
      (profileXi j/profileFrequency j)*(∫ p in Ioo (0:ℝ) s, deriv J p*(legendreValue j p)^2/F p) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro p hp
    dsimp only [f,spatialNormalProfileSummand,C]
    ring
  let A (j : ℕ) := profileXi j/(profileFrequency j)^3*spatialWeight s^4*
    spatialNormalWronskian hypergeometricF j s*spatialNormalWronskian spatialNormalF₂ j s
  let u := spatialWeight s^2*F s
  have hTerm (j : ℕ) : A j=-((u*f j s)-(∫ p in Ioo (0:ℝ) s, f j p*C p)) := by
    have hν : profileFrequency j≠0 := by unfold profileFrequency; positivity
    have hA := spatialNormal_mode_summation_integral j hs
    dsimp only at hA
    unfold A
    calc
      _ = (profileXi j/(profileFrequency j)^3)*(spatialWeight s^4*
          spatialNormalWronskian hypergeometricF j s*spatialNormalWronskian spatialNormalF₂ j s) := by ring
      _ = _ := by
        rw [hA,hInt]
        dsimp only [f,spatialNormalProfileSummand,F,J,u]
        field_simp [hν]
  have hF : HasSum (fun j => f j s) (fLimit s) := hProfile s hs
  have h := ((hF.mul_left u).sub hS).neg
  change HasSum A _
  rw [show A=(fun j => -((u*f j s)-(∫ p in Ioo (0:ℝ) s, f j p*C p))) from funext hTerm]
  convert h using 1
  rw [he]
  dsimp only [fLimit,u,G,F]
  ring

/-- The summand of the normal mode input series, with its uniform bound. -/
theorem spatialNormal_mode_input_summand_bound (j : ℕ) {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    ‖profileXi j/(profileFrequency j)^3*spatialNormalModeInput j s‖≤2*(|profileXi j|/profileFrequency j) := by
  have hν : 0<profileFrequency j := by unfold profileFrequency; positivity
  rw [norm_mul,norm_div,norm_pow,Real.norm_of_nonneg hν.le,Real.norm_eq_abs (profileXi j)]
  calc
    _ ≤ (|profileXi j|/(profileFrequency j)^3)*(2*(profileFrequency j)^2) := by
      exact mul_le_mul_of_nonneg_left (spatialNormal_mode_uniform_bound j hs).2 (by positivity)
    _ = _ := by field_simp [hν.ne']

/-- The exact sum of the mode inputs after evaluating the Wronskian sum. -/
theorem spatialNormal_mode_input_hasSum
    (hXi : Summable (fun j => |profileXi j|/profileFrequency j))
    (hProfile : ∀ p∈Ioo (0:ℝ) 1, HasSum (fun j => spatialNormalProfileSummand j p)
      (π*spatialWeight p*(spatialNormalProduct p)^2))
    {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    HasSum (fun j => profileXi j/(profileFrequency j)^3*spatialNormalModeInput j s)
      ((16/3)*spatialZOne s) := by
  let F := spatialNormalProduct s
  let J := spatialNormalSummationWeight s
  let W (j : ℕ) := profileXi j/(profileFrequency j)^3*spatialWeight s^4*
    spatialNormalWronskian hypergeometricF j s*spatialNormalWronskian spatialNormalF₂ j s
  have hF : 0<F := zero_lt_one.trans_le (spatialNormalProduct_ge_one hs)
  have hw : 0<spatialWeight s := by unfold spatialWeight; exact sqrt_pos.2 (mul_pos hs.1 (sub_pos.mpr hs.2))
  have hJ : 0<J := by dsimp only [J,spatialNormalSummationWeight]; positivity
  have hW : HasSum W (-(π/3)*(spatialWeight s*F)^3) := spatialNormal_wronskian_hasSum hXi hProfile hs
  have hS := ((hProfile s hs).div_const F).sub (hW.div_const J)
  have hT (j : ℕ) : profileXi j/(profileFrequency j)^3*spatialNormalModeInput j s =
      spatialNormalProfileSummand j s/F-W j/J := by
    have hν : profileFrequency j≠0 := by unfold profileFrequency; positivity
    dsimp only [spatialNormalModeInput,spatialNormalProfileSummand,W,J,spatialNormalSummationWeight]
    change profileXi j/(profileFrequency j)^3*((profileFrequency j)^2*(legendreValue j s)^2/F-
      spatialWeight s^2*spatialNormalWronskian hypergeometricF j s*spatialNormalWronskian spatialNormalF₂ j s/F^2)=_
    have hJ₀ : spatialNormalProduct s≠0 := hF.ne'
    field_simp [hν,hw.ne',hF.ne',hJ₀]
    ring
  simp_rw [hT]
  convert hS using 1
  dsimp only [J,spatialNormalSummationWeight]
  change (16/3)*spatialZOne s=π*spatialWeight s*F^2/F-
    (-(π/3)*(spatialWeight s*F)^3)/(spatialWeight s^2*F^2)
  have hZ : spatialZOne s=(π/4)*spatialWeight s*F := by
    dsimp only [spatialZOne,F,spatialNormalProduct,spatialNormalF₂]
    ring
  rw [hZ]
  field_simp [hF.ne',hw.ne']
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
