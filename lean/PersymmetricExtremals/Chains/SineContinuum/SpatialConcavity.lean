import PersymmetricExtremals.Chains.SineContinuum.FrobeniusSolutions

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology

noncomputable section

/-- The weight in the spatial estimate of §4. -/
def spatialWeight (p : ℝ) : ℝ := sqrt (p*(1-p))

/-- The canonical weighted diagonal (Z_1=w S_*) in §4. -/
def spatialZOne (p : ℝ) : ℝ :=
  π/4*spatialWeight p*hypergeometricF p*hypergeometricF (1-p)

private def spatialWeightFirst (p : ℝ) : ℝ := (1-2*p)/(2*spatialWeight p)

private theorem spatialWeight_pos {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) : 0 < spatialWeight p :=
  sqrt_pos.mpr (mul_pos hp.1 (sub_pos.mpr hp.2))

private theorem spatialWeight_sq {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    spatialWeight p^2 = p*(1-p) :=
  sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))

private theorem spatialWeight_hasDerivAt {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt spatialWeight (spatialWeightFirst p) p := by
  have h : HasDerivAt (fun p : ℝ => p*(1-p)) (1-2*p) p := by
    have h := (hasDerivAt_id p).mul ((hasDerivAt_id p).const_sub 1)
    convert h using 1
    · rfl
    · simp only [id,one_mul]
      ring
  have hD := (hasDerivAt_sqrt (mul_pos hp.1 (sub_pos.mpr hp.2)).ne').comp p h
  convert hD using 1
  · rfl
  · unfold spatialWeightFirst spatialWeight
    ring

private theorem spatialWeightFirst_hasDerivAt {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt spatialWeightFirst (-1/(4*spatialWeight p^3)) p := by
  let w := spatialWeight p
  let a := 1-2*p
  have hpw : 0 < w := spatialWeight_pos hp
  have hs := spatialWeight_sq hp
  change w^2=p*(1-p) at hs
  have hrel : 4*w^2+a^2=1 := by unfold a; rw [hs]; ring
  have hN : HasDerivAt (fun t : ℝ => 1-2*t) (-2) p := by
    simpa only [id,mul_one] using ((hasDerivAt_id p).const_mul (2:ℝ)).const_sub 1
  have hDen : HasDerivAt (fun t : ℝ => 2*spatialWeight t) (2*spatialWeightFirst p) p :=
    (spatialWeight_hasDerivAt hp).const_mul 2
  have hD := hN.div hDen (show 2*spatialWeight p≠0 by positivity)
  have hE : (-2*(2*w)-a*(2*(a/(2*w))))/(2*w)^2 = -1/(4*w^3) := by
    calc
      _ = -(4*w^2+a^2)/(4*w^3) := by field_simp [hpw.ne']; ring
      _ = _ := by rw [hrel]
  convert hD using 1
  · rfl
  · exact hE.symm

theorem spatialWeight_second_derivative {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (deriv spatialWeight) (-1/(4*spatialWeight p^3)) p := by
  apply (spatialWeightFirst_hasDerivAt hp).congr_of_eventuallyEq
  exact eventually_of_mem (isOpen_Ioo.mem_nhds hp) fun s hs => (spatialWeight_hasDerivAt hs).deriv

private def spatialReflectedSolution : HypergeometricSolution where
  value := fun p => hypergeometricF (1-p)
  firstDerivative := fun p => -regularSolution.firstDerivative (1-p)
  secondDerivative := fun p => regularSolution.secondDerivative (1-p)
  hasDerivAt_value := by
    intro p hp
    have h := (regularSolution.hasDerivAt_value (1-p) (reflect_mem hp)).comp p
      ((hasDerivAt_id p).const_sub 1)
    convert h using 1
    · rfl
    · simp
  hasDerivAt_first := by
    intro p hp
    have h := ((regularSolution.hasDerivAt_first (1-p) (reflect_mem hp)).comp p
      ((hasDerivAt_id p).const_sub 1)).neg
    convert h using 1
    · rfl
    · simp
  equation := by
    intro p hp
    have h := regularSolution.equation (1-p) (reflect_mem hp)
    change (1-p)*(1-(1-p))*regularSolution.secondDerivative (1-p)+
      (1-2*(1-p))*regularSolution.firstDerivative (1-p)-(1/4)*hypergeometricF (1-p)=0 at h
    linear_combination h

theorem spatialHypergeometric_reflected_derivative {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    deriv (fun t => hypergeometricF (1-t)) p = -deriv hypergeometricF (1-p) := by
  rw [show deriv hypergeometricF (1-p) =
    regularSolution.firstDerivative (1-p) from
    (regularSolution.hasDerivAt_value _ (reflect_mem hp)).deriv]
  exact (spatialReflectedSolution.hasDerivAt_value p hp).deriv


theorem spatialHypergeometric_derivative_pos {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    0 < deriv hypergeometricF p := by
  rw [show deriv hypergeometricF p = regularSolution.firstDerivative p from
    (regularSolution.hasDerivAt_value p hp).deriv]
  have hNorm : ‖p‖ < 1 := by simpa only [Real.norm_eq_abs,abs_of_pos hp.1] using hp.2
  have hs := series_summable
    (derivativeCoefficients_bound regularCoefficient 1 0 zero_le_one regular_bound) hNorm
  have hterm (n : ℕ) : 0 ≤ derivativeCoefficients regularCoefficient n*p^n := by
    unfold derivativeCoefficients
    exact mul_nonneg (mul_nonneg (by positivity) (regularCoefficient_nonneg (n+1)))
      (pow_nonneg hp.1.le _)
  have h := hs.le_tsum 0 (fun n _ => hterm n)
  have h0 : derivativeCoefficients regularCoefficient 0*p^0 = 1/4 := by
    unfold derivativeCoefficients
    have h := regularCoefficient_succ 0
    norm_num [regularCoefficient_zero] at h
    norm_num [h]
  rw [h0] at h
  exact (by norm_num : (0:ℝ)<1/4).trans_le h

private theorem spatial_weighted_solution_divergence (F : HypergeometricSolution)
    {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => spatialWeight s^2 * deriv F.value s) (F.value p/4) p := by
  have hW : HasDerivAt (fun s : ℝ => s*(1-s)) (1-2*p) p := by
    convert (hasDerivAt_id p).mul ((hasDerivAt_id p).const_sub 1) using 1
    · rfl
    · simp only [id,one_mul]
      ring
  have h := hW.mul (F.hasDerivAt_first p hp)
  have hD : HasDerivAt (fun s => s*(1-s)*F.firstDerivative s) (F.value p/4) p :=
    h.congr_deriv (by
      have hE := F.equation p hp
      linear_combination hE)
  apply hD.congr_of_eventuallyEq
  exact eventually_of_mem (isOpen_Ioo.mem_nhds hp) fun z hz => by
    change spatialWeight z^2 * deriv F.value z = z*(1-z)*F.firstDerivative z
    rw [spatialWeight_sq hz,(F.hasDerivAt_value z hz).deriv]

theorem spatialHypergeometric_divergence {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => spatialWeight s^2*deriv hypergeometricF s)
      (hypergeometricF p/4) p ∧
    HasDerivAt (fun s => spatialWeight s^2*deriv (fun t => hypergeometricF (1-t)) s)
      (hypergeometricF (1-p)/4) p :=
  ⟨spatial_weighted_solution_divergence regularSolution hp,
    spatial_weighted_solution_divergence spatialReflectedSolution hp⟩

private theorem spatial_weighted_solution_second (F : HypergeometricSolution)
    {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    spatialWeight p*F.secondDerivative p =
      F.value p/(4*spatialWeight p)-2*spatialWeightFirst p*F.firstDerivative p := by
  let w := spatialWeight p
  have hw : w≠0 := (spatialWeight_pos hp).ne'
  have hW : 2*w*spatialWeightFirst p=1-2*p := by
    unfold spatialWeightFirst
    change 2*w*((1-2*p)/(2*w))=_
    field_simp [hw]
  have h := F.equation p hp
  rw [← spatialWeight_sq hp,← hW] at h
  change w*F.secondDerivative p = F.value p/(4*w)-2*spatialWeightFirst p*F.firstDerivative p
  apply mul_left_cancel₀ hw
  have hFrac : w*(F.value p/(4*w))=F.value p/4 := by field_simp [hw]
  rw [mul_sub,hFrac]
  linear_combination h

private theorem spatial_solution_actual_second (F : HypergeometricSolution)
    {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (deriv F.value)
      (F.value p/(4*spatialWeight p^2)-
        2*deriv spatialWeight p*deriv F.value p/spatialWeight p) p := by
  have hw : spatialWeight p≠0 := (spatialWeight_pos hp).ne'
  have he := spatial_weighted_solution_second F hp
  have h : F.secondDerivative p =
      F.value p/(4*spatialWeight p^2)-
        2*deriv spatialWeight p*deriv F.value p/spatialWeight p := by
    rw [(spatialWeight_hasDerivAt hp).deriv,(F.hasDerivAt_value p hp).deriv]
    apply mul_left_cancel₀ hw
    rw [he,mul_sub]
    have hFirst : spatialWeight p*(F.value p/(4*spatialWeight p^2))=
        F.value p/(4*spatialWeight p) := by field_simp [hw]
    have hSecond : spatialWeight p*(2*spatialWeightFirst p*F.firstDerivative p/spatialWeight p)=
        2*spatialWeightFirst p*F.firstDerivative p := by field_simp [hw]
    rw [hFirst,hSecond]
  apply ((F.hasDerivAt_first p hp).congr_deriv h).congr_of_eventuallyEq
  exact eventually_of_mem (isOpen_Ioo.mem_nhds hp) fun z hz => (F.hasDerivAt_value z hz).deriv

theorem spatialHypergeometric_second_derivatives {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (deriv hypergeometricF)
      (hypergeometricF p/(4*spatialWeight p^2)-
        2*deriv spatialWeight p*deriv hypergeometricF p/spatialWeight p) p ∧
    HasDerivAt (deriv (fun t => hypergeometricF (1-t)))
      (hypergeometricF (1-p)/(4*spatialWeight p^2)-
        2*deriv spatialWeight p*deriv (fun t => hypergeometricF (1-t)) p/spatialWeight p) p :=
  ⟨spatial_solution_actual_second regularSolution hp,spatial_solution_actual_second spatialReflectedSolution hp⟩


private def spatialZOneFirst (p : ℝ) : ℝ :=
  π/4 * ((spatialWeightFirst p*regularSolution.value p+
    spatialWeight p*regularSolution.firstDerivative p)*spatialReflectedSolution.value p+
    spatialWeight p*regularSolution.value p*spatialReflectedSolution.firstDerivative p)

private theorem spatialZOne_hasDerivAt {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt spatialZOne (spatialZOneFirst p) p := by
  have h := (((spatialWeight_hasDerivAt hp).mul (regularSolution.hasDerivAt_value p hp)).mul
    (spatialReflectedSolution.hasDerivAt_value p hp)).const_mul (π/4)
  convert h using 1
  · funext x
    change π/4*spatialWeight x*regularSolution.value x*spatialReflectedSolution.value x =
      π/4*(spatialWeight x*regularSolution.value x*spatialReflectedSolution.value x)
    ring
  · unfold spatialZOneFirst
    rfl

theorem spatialZOne_second_derivative {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (deriv spatialZOne)
      (π/4*(hypergeometricF p*hypergeometricF (1-p)*
        (1/(2*spatialWeight p)-1/(4*spatialWeight p^3))+
        2*spatialWeight p*deriv hypergeometricF p*deriv (fun t => hypergeometricF (1-t)) p)) p := by
  have hW := spatialWeight_hasDerivAt hp
  have hW₂ := spatialWeightFirst_hasDerivAt hp
  have hF₁ := regularSolution.hasDerivAt_value p hp
  have hF₁₂ := regularSolution.hasDerivAt_first p hp
  have hF₂ := spatialReflectedSolution.hasDerivAt_value p hp
  have hF₂₂ := spatialReflectedSolution.hasDerivAt_first p hp
  have h := ((((hW₂.mul hF₁).add (hW.mul hF₁₂)).mul hF₂).add
    (((hW.mul hF₁).mul hF₂₂))).const_mul (π/4)
  have hA := spatial_weighted_solution_second regularSolution hp
  have hB := spatial_weighted_solution_second spatialReflectedSolution hp
  have hD : HasDerivAt spatialZOneFirst
      (π/4*(hypergeometricF p*hypergeometricF (1-p)*
        (1/(2*spatialWeight p)-1/(4*spatialWeight p^3))+
        2*spatialWeight p*deriv hypergeometricF p*deriv (fun t => hypergeometricF (1-t)) p)) p := by
    convert h using 1
    · funext x
      rfl
    · rw [show deriv hypergeometricF p = regularSolution.firstDerivative p from hF₁.deriv,
        show deriv (fun t => hypergeometricF (1-t)) p =
          spatialReflectedSolution.firstDerivative p from hF₂.deriv]
      change π/4*(regularSolution.value p*spatialReflectedSolution.value p*
        (1/(2*spatialWeight p)-1/(4*spatialWeight p^3))+
        2*spatialWeight p*regularSolution.firstDerivative p*spatialReflectedSolution.firstDerivative p) = _
      have hE : π/4*(regularSolution.value p*spatialReflectedSolution.value p*
        (1/(2*spatialWeight p)-1/(4*spatialWeight p^3))+
        2*spatialWeight p*regularSolution.firstDerivative p*spatialReflectedSolution.firstDerivative p) =
        π/4*((-1/(4*spatialWeight p^3))*regularSolution.value p*spatialReflectedSolution.value p+
          2*spatialWeightFirst p*(regularSolution.firstDerivative p*spatialReflectedSolution.value p+
            regularSolution.value p*spatialReflectedSolution.firstDerivative p)+
          (spatialWeight p*regularSolution.secondDerivative p)*spatialReflectedSolution.value p+
          regularSolution.value p*(spatialWeight p*spatialReflectedSolution.secondDerivative p)+
          2*spatialWeight p*regularSolution.firstDerivative p*spatialReflectedSolution.firstDerivative p) := by
        rw [hA,hB]
        ring
      rw [hE]
      simp only [Pi.mul_apply,Pi.add_apply]
      ring
  apply hD.congr_of_eventuallyEq
  exact eventually_of_mem (isOpen_Ioo.mem_nhds hp) fun s hs => (spatialZOne_hasDerivAt hs).deriv

theorem spatialZOne_weighted_concavity {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    (1/2)*deriv (deriv spatialZOne) p-(1/4)*spatialZOne p/spatialWeight p^2 =
      -spatialZOne p/(8*spatialWeight p^4)-
        (π/4)*spatialWeight p*deriv hypergeometricF p*deriv hypergeometricF (1-p) ∧
    -spatialZOne p/(8*spatialWeight p^4)-
        (π/4)*spatialWeight p*deriv hypergeometricF p*deriv hypergeometricF (1-p)<0 := by
  have hw := spatialWeight_pos hp
  have hF₁ := hypergeometricF_pos (Ioo_subset_Ico_self hp)
  have hF₂ := hypergeometricF_pos (Ioo_subset_Ico_self (reflect_mem hp))
  have hD₁ := spatialHypergeometric_derivative_pos hp
  have hD₂ := spatialHypergeometric_derivative_pos (reflect_mem hp)
  constructor
  · rw [(spatialZOne_second_derivative hp).deriv,spatialHypergeometric_reflected_derivative hp]
    unfold spatialZOne
    field_simp [hw.ne']
    ring
  · unfold spatialZOne
    rw [neg_div]
    have ha : 0 < (π/4*spatialWeight p*hypergeometricF p*
        hypergeometricF (1-p))/(8*spatialWeight p^4) := by positivity
    have hb : 0 < (π/4)*spatialWeight p*deriv hypergeometricF p*deriv hypergeometricF (1-p) := by positivity
    linarith

end
end PersymmetricExtremals.Chains.SineContinuum
