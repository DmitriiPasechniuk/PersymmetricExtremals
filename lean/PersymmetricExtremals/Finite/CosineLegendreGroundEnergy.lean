import PersymmetricExtremals.Finite.CosineLegendreCellMass
import PersymmetricExtremals.Finite.CosineLegendreDiagonalProof
import PersymmetricExtremals.Chains.SineContinuum.LegendreFormSmoothness
import PersymmetricExtremals.Chains.SineContinuum.WeightedCauchy

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory
open Chains.SineContinuum Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

private theorem elementary_mass_leakage (hβ : -1 < β) (n : ℕ) :
    legendreStep β n*sin (legendreStep β n/2) ≤ 4*cosineLeakage β n := by
  let h := legendreStep β n
  let x := h/4
  have hh : 0 < h := legendreStep_pos hβ n
  have hv : (3/8:ℝ) ≤ legendreShift β := by
    unfold legendreShift center betaRight
    linarith only [hβ]
  have hπ : h ≤ 4*π/3 := by
    have hn : (3/4:ℝ) ≤ (n:ℝ)+2*legendreShift β := by
      linarith only [hv,Nat.cast_nonneg (α := ℝ) n]
    have he := mul_le_mul_of_nonneg_right hn hh.le
    rw [legendreStep_mul hβ n] at he
    linarith only [he]
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x < π/2 := by dsimp [x]; linarith only [hπ,pi_pos]
  have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith only [hx,pi_pos],hx'⟩
  have hsin : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx (by linarith only [hx',pi_pos])
  have he := le_tan hx hx'
  rw [tan_eq_sin_div_cos] at he
  have hsc : x*cos x ≤ sin x := (le_div_iff₀ hcos).mp he
  have hmult := mul_le_mul_of_nonneg_left hsc (show 0 ≤ 8*sin x by positivity)
  unfold cosineLeakage
  change h*sin (h/2) ≤ 4*(1-cos (h/2))
  rw [show h/2=2*x by dsimp [x]; ring,sin_two_mul]
  have e : 1-cos (2*x) = 2*sin x^2 := by linarith only [sin_sq_eq_half_sub x]
  rw [e]
  have hcal : h*(2*sin x*cos x) = (8*sin x)*(x*cos x) := by dsimp [x]; ring
  rw [hcal]
  convert hmult using 1
  ring

theorem legendreCell_integral_cauchy (hβ : -1 < β) (i m : Fin (n+1)) :
    let t := legendreNode β n i
    (legendreGroundFlow β n i m)^2 ≤
      (1/16)*(∫ s in legendreCell β n m, sin s)*
        (∫ s in legendreCell β n m, sin s*(kernel s t)^2) := by
  dsimp only
  let a := legendreBoundary β n m.val
  let b := legendreBoundary β n (m.val+1)
  let t := legendreNode β n i
  let ψ := fun s => kernel s t
  have h := legendreBoundary_atNode hβ m m
  have hab : a < b := (h.1.mpr le_rfl).trans (h.2.mpr le_rfl)
  have houter := legendreBoundary_outerBounds hβ m
  have hsub : Icc a b ⊆ Icc (0:ℝ) π :=
    fun _ hx => ⟨houter.1.trans hx.1,hx.2.trans houter.2⟩
  have hnon (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ sin s :=
    sin_nonneg_of_nonneg_of_le_pi (hsub hs).1 (hsub hs).2
  have hmass : 0 < ∫ s in a..b, sin s := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (continuous_sin.intervalIntegrable _ _) _ hab
    intro s hs
    exact sin_pos_of_pos_of_lt_pi (houter.1.trans_lt hs.1) (hs.2.trans_le houter.2)
  have hψ : ContinuousOn ψ (Icc a b) := (kernel_continuousOn_closed (legendreNode_mem hβ i)).mono hsub
  have hc := integral_weighted_cauchy hab.le continuous_sin.continuousOn hψ hnon hmass
  have he (f : ℝ → ℝ) : (∫ s in a..b, f s) = ∫ s in legendreCell β n m, f s := by
    rw [intervalIntegral.integral_of_le hab.le]
    change (∫ s in Ioc a b, f s) = ∫ s in Icc a b, f s
    rw [integral_Icc_eq_integral_Ioc]
  simp only [he] at hc
  rw [legendreGroundFlow_setIntegral hβ]
  change ((1/4)*(∫ s in legendreCell β n m, sin s*ψ s))^2 ≤
    (1/16)*(∫ s in legendreCell β n m, sin s)*
      (∫ s in legendreCell β n m, sin s*(ψ s)^2)
  nlinarith only [hc]

theorem legendreGround_interior_charge (hβ : -1 < β) (i m : Fin (n+1))
    (hm₀ : 0 < m.val) (hmₙ : m.val < n) :
    legendreScale β n*(legendreGroundFlow β n i m)^2 /
        groundConductance (betaModel hβ n) (betaGround hβ n) m ≤
      (1/4)*∫ s in legendreCell β n m, sin s*(kernel s (legendreNode β n i))^2 := by
  let h := legendreStep β n
  let v := legendreShift β
  let e := cosineLeakage β n
  let a := legendreNode β n m
  let t := legendreNode β n i
  let E := ∫ s in legendreCell β n m, sin s*(kernel s t)^2
  have ha := legendreNode_mem hβ m
  have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hs₀ : 0 < sin (v*h) := by
    have hz := legendreNode_mem hβ (0 : Fin (n+1))
    rw [show legendreNode β n (0 : Fin (n+1)) = v*h by simp [legendreNode,v,h]] at hz
    exact sin_pos_of_pos_of_lt_pi hz.1 hz.2
  have he : 0 < e := (div_pos (pow_pos (legendreStep_pos hβ n) 2) (by positivity)).trans_le
    (cosineLeakage_bounds hβ n).1
  have hq : 0 < e*(sin a/sin (v*h)) := mul_pos he (div_pos hs hs₀)
  have hE : 0 ≤ E := by
    apply setIntegral_nonneg (show MeasurableSet (legendreCell β n m) from measurableSet_Icc)
    intro s hs
    have hbd := legendreBoundary_outerBounds hβ m
    exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi
      (hbd.1.trans hs.1) (hs.2.trans hbd.2)) (sq_nonneg _)
  have hc := legendreCell_integral_cauchy hβ i m
  dsimp only at hc
  rw [interiorCell_sine_mass hβ m hm₀ hmₙ] at hc
  have hβg : (betaGround hβ n m)^2 = sin a/sin (v*h) :=
    half_ground_square (betaRight_pos hβ) m
  rw [legendreGroundConductance_eq hβ, hβg]
  have hg : 0 < legendreScale β n := div_pos (legendreStep_pos hβ n)
    (mul_pos (by norm_num) hs₀)
  have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc hg.le) hq.le
  change legendreScale β n*(legendreGroundFlow β n i m)^2/(e*(sin a/sin (v*h))) ≤
    legendreScale β n*((1/16)*(2*sin a*sin (h/2))*E)/(e*(sin a/sin (v*h))) at h1
  refine h1.trans ?_
  have heq : legendreScale β n*((1/16)*(2*sin a*sin (h/2))*E)/(e*(sin a/sin (v*h))) =
      (h*sin (h/2))/(16*e)*E := by
    change (h/(2*sin (v*h)))*((1/16)*(2*sin a*sin (h/2))*E)/(e*(sin a/sin (v*h)))=_
    generalize hz : sin (v*h) = z at hs₀ ⊢
    field_simp [hs.ne',hs₀.ne',he.ne']
  rw [heq]
  apply mul_le_mul_of_nonneg_right _ hE
  apply (div_le_iff₀ (mul_pos (by norm_num) he)).mpr
  have hh := elementary_mass_leakage hβ n
  change h*sin (h/2) ≤ 4*e at hh
  linarith only [hh]

theorem legendreGround_endpoint_charge (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ i : Fin (n+1),
      let t := legendreNode β n i
      t ≤ π/2 → ∀ m : Fin (n+1), (m=0 ∨ m=Fin.last n) →
        legendreScale β n*(legendreGroundFlow β n i m)^2/
          groundConductance (betaModel hβ n) (betaGround hβ n) m ≤
          C*(legendreStep β n)^2*(legendreLog t)^2 := by
  obtain ⟨B,hB,hB'⟩ := kernel_abs_uniform_from_source_left
  let v := legendreShift β
  let R := (1/4)*B*((v+1/2)^2/2)
  let K := π/(4*v)
  let C := K*R^2*(2*π^2)
  have hv := legendreShift_pos hβ
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n hn i
  dsimp only
  intro hi m hm
  let h := legendreStep β n
  let t := legendreNode β n i
  let ℓ := legendreLog t
  let k := legendreScale β n
  let e := cosineLeakage β n
  let g := legendreGroundFlow β n i m
  let M := legendreCellAbsMax β n i m
  have ht := legendreNode_mem hβ i
  have hℓ : 0 ≤ ℓ := zero_le_one.trans (legendreLog_ge_one ht.1 ht.2.le)
  have hh := legendreStep_pos hβ n
  have hk := legendreScale_pos hβ n
  have hE := (cosineLeakage_bounds hβ n).1
  have he : 0 < e := (by positivity : 0 < h^2/(2*π^2)).trans_le hE
  have heq : groundConductance (betaModel hβ n) (betaGround hβ n) m=e := by
    rw [legendreGroundConductance_eq]
    obtain ⟨h₀,h₁⟩ := endpointGround_sq_one hβ n
    rcases hm with rfl | rfl
    · rw [h₀,mul_one]
    · rw [h₁,mul_one]
  have hM : M ≤ B*ℓ := by
    obtain ⟨s,hs,he⟩ := (legendreCellAbsMax_spec hβ i m).1
    change M=|kernel s t| at he
    rw [he]
    have ho := legendreBoundary_outerBounds hβ m
    exact hB' t ⟨ht.1,hi⟩ s ⟨ho.1.trans hs.1,hs.2.trans ho.2⟩
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans
    ((legendreCellAbsMax_spec hβ i m).2 _ (legendreCell_node_mem hβ m))
  have hG : |g| ≤ R*h^2*ℓ := by
    rw [show g=(1/4)*(∫ s in legendreCell β n m, sin s*kernel s t) from
      legendreGroundFlow_setIntegral hβ i m]
    have hi' := legendreCell_sine_integral_abs_le hβ i m
    have hm' := endpointCell_sine_mass_le hβ hn hm
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    calc
      _ ≤ (1/4)*(M*(((v+1/2)^2/2)*h^2)) :=
        mul_le_mul_of_nonneg_left (hi'.trans (mul_le_mul_of_nonneg_left hm' hM₀)) (by norm_num)
      _ ≤ (1/4)*(B*ℓ*(((v+1/2)^2/2)*h^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (by positivity)) (by norm_num)
      _ = _ := by dsimp only [R]; ring
  have hG' : g^2 ≤ (R*h^2*ℓ)^2 := by
    rw [← sq_abs g]
    exact pow_le_pow_left₀ (abs_nonneg _) hG 2
  change k*g^2/groundConductance (betaModel hβ n) (betaGround hβ n) m ≤ C*h^2*ℓ^2
  rw [heq]
  calc
    _ ≤ K*(R*h^2*ℓ)^2/e :=
      div_le_div_of_nonneg_right (mul_le_mul (legendreScale_le hβ n) hG' (sq_nonneg _) hK.le) he.le
    _ ≤ K*(R*h^2*ℓ)^2/(h^2/(2*π^2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hE
    _ = _ := by
      dsimp only [C]
      field_simp [hh.ne', pi_ne_zero]

end
end PersymmetricExtremals.Finite.CosineModel
