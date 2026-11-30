import PersymmetricExtremals.Chains.StringMeasure.FreeStringMode

namespace PersymmetricExtremals.Chains.StringMeasure

open GroundState Sobolev MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ENNReal

noncomputable section

private theorem derivative_eq_zero_const {f : ℝ → ℝ} (hd : ∀ x, HasDerivAt f 0 x) (x : ℝ) :
    f x = f 0 := by
  have hc : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (hd y).differentiableAt, ?_⟩
    rw [show deriv f = fun _ => 0 from funext fun y => (hd y).deriv]
    exact continuous_const
  have h := locallyAC_integral_eq_sub
    (fun _ _ => hc.contDiffOn.absolutelyContinuousOnInterval) (Eventually.of_forall hd) 0 x
  rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at h
  exact h

theorem freeString_zero_mode (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x)
    (hc : HasCompactSupport m.value) {f : ℝ → ℝ} :
    FreeStringMode m hm hc 0 f ↔ ∃ c : ℝ, f = fun _ => c := by
  constructor
  · intro h
    let a := deriv f 0
    have hae : ∀ᵐ x : ℝ, HasDerivAt (deriv f) 0 x := by
      simpa only [neg_zero,zero_mul] using h.equation
    have hd (x : ℝ) : deriv f x = a := derivative_eq_zero_const
      (locallyAC_hasDerivAt_of_continuous h.locallyAC hae continuous_const) x
    have hlin (x : ℝ) : f x - f 0 = a*x := by
      let v (x : ℝ) := f x-a*x
      have hder (y : ℝ) : HasDerivAt v 0 y := by
        have H := (h.differentiable y).hasDerivAt.sub ((hasDerivAt_id y).const_mul a)
        exact H.congr_deriv (by simp only [hd, mul_one, sub_self])
      have he := derivative_eq_zero_const hder x
      dsimp only [v] at he
      linarith
    obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1 h.bounded
    have hb (x : ℝ) : |f x| ≤ M := by
      simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hM (mem_range_self x)
    have ha : a = 0 := by
      by_contra hn
      have hMa : 0 ≤ M := (abs_nonneg (f 0)).trans (hb 0)
      have hp : 0 < |a| := abs_pos.mpr hn
      let x := (2*M+1)/|a|
      have hx : 0 < x := div_pos (by linarith) hp
      have H := (abs_sub (f x) (f 0)).trans (add_le_add (hb x) (hb 0))
      rw [hlin,abs_mul,abs_of_pos hx] at H
      have hxA : |a| * x = 2*M+1 := by
        rw [mul_comm]
        exact div_mul_cancel₀ _ hp.ne'
      linarith
    refine ⟨f 0,funext fun x => ?_⟩
    simpa only [ha,zero_mul,sub_eq_zero] using hlin x
  · rintro ⟨c,rfl⟩
    have hD : deriv (fun _ : ℝ => c) = 0 := funext fun x => (hasDerivAt_const x c).deriv
    refine ⟨differentiable_const _,?_,?_,?_⟩
    · rw [hD]
      intro a b
      exact (contDiff_const : ContDiff ℝ 1 (0:ℝ→ℝ)).contDiffOn.absolutelyContinuousOnInterval
    · simp only [hD,neg_zero,zero_mul]
      exact Eventually.of_forall fun x => hasDerivAt_const x (0:ℝ)
    · simpa only [range_const] using (isCompact_singleton : IsCompact ({c}:Set ℝ)).isBounded

private theorem bounded_exp_sum_first_coeff_zero {u : ℝ → ℝ} {A B M : ℝ}
    (hform : ∀ x, 2*u x = A*exp x+B*exp (-x)) (hb : ∀ x, |u x| ≤ M) :
    A = 0 := by
  by_contra hn
  have ht := tendsto_exp_atTop.const_mul_atTop (abs_pos.mpr hn)
  have hev := (tendsto_atTop.1 ht (2*M+|B|+1)).and (eventually_ge_atTop (0:ℝ))
  obtain ⟨x,hx,hx'⟩ := hev.exists
  have hsmall : exp (-x) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hx')
  have he : A*exp x = 2*u x-B*exp (-x) := by linarith [hform x]
  have hbound : |A| *exp x ≤ 2*M+|B| := by
    rw [← abs_of_nonneg (exp_pos x).le, ← abs_mul, he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num),
      abs_mul, abs_of_pos (exp_pos (-x))]
    exact add_le_add (mul_le_mul_of_nonneg_left (hb x) (by norm_num))
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsmall (abs_nonneg B))
  linarith

private theorem homogeneous_solution (u d : ℝ → ℝ)
    (hu : ∀ x, HasDerivAt u (d x) x) (hda : ∀ a b, AbsolutelyContinuousOnInterval d a b)
    (hd : ∀ᵐ x, HasDerivAt d (u x) x) (M : ℝ) (hb : ∀ x, |u x| ≤ M) :
    u = 0 := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hd' := locallyAC_hasDerivAt_of_continuous hda hd hc
  let A := u 0 + d 0
  let B := u 0 - d 0
  have hA (x : ℝ) : u x + d x = A * exp x := by
    let P := fun x : ℝ => exp (-x) * (u x + d x)
    have hP (x : ℝ) : HasDerivAt P 0 x := by
      have h := ((hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).mul ((hu x).add (hd' x))
      exact h.congr_deriv (by dsimp only [Function.comp_apply,Pi.add_apply,Pi.sub_apply]; ring)
    have h := derivative_eq_zero_const hP x
    change exp (-x) * (u x+d x) = exp (-0)*A at h
    rw [neg_zero, exp_zero, one_mul] at h
    calc
      _ = exp x * (exp (-x)*(u x+d x)) := by rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
      _ = _ := by rw [h, mul_comm]
  have hB (x : ℝ) : u x - d x = B * exp (-x) := by
    let Q := fun x : ℝ => exp x * (u x - d x)
    have hQ (x : ℝ) : HasDerivAt Q 0 x := by
      have h := (hasDerivAt_exp x).mul ((hu x).sub (hd' x))
      exact h.congr_deriv (by dsimp only [Function.comp_apply,Pi.add_apply,Pi.sub_apply]; ring)
    have h := derivative_eq_zero_const hQ x
    change exp x * (u x-d x) = exp 0*B at h
    rw [exp_zero, one_mul] at h
    calc
      _ = exp (-x) * (exp x*(u x-d x)) := by rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
      _ = _ := by rw [h, mul_comm]
  have hform (x : ℝ) : 2 * u x = A * exp x + B * exp (-x) := by
    linear_combination hA x + hB x
  have hzeroA := bounded_exp_sum_first_coeff_zero hform hb
  have hflip (x : ℝ) : 2*(fun z : ℝ => u (-z)) x = B*exp x + A*exp (-x) := by
    simpa only [neg_neg, add_comm] using hform (-x)
  have hzeroB := bounded_exp_sum_first_coeff_zero hflip (fun x => hb (-x))
  funext x
  have h := hform x
  simpa [hzeroA,hzeroB] using h

/-- The exponentially decaying Green kernel gives the unique bounded solution
of the inhomogeneous equation with locally absolutely continuous slope. -/
theorem bounded_eq_convolution {j u d : ℝ → ℝ} (hj : Integrable j)
    (hu : ∀ x, HasDerivAt u (d x) x) (hda : ∀ a b, AbsolutelyContinuousOnInterval d a b)
    (hd : ∀ᵐ x, HasDerivAt d (u x - 2*j x) x) (M : ℝ) (hb : ∀ x, |u x| ≤ M) :
    u = packingRep (convolution j) := by
  let w : ℝ → ℝ := fun x => u x - packingRep (convolution j) x
  let e : ℝ → ℝ := fun x => d x - convolutionSlope j x
  have hw (x : ℝ) : HasDerivAt w (e x) x := (hu x).sub (convolution_hasDerivAt hj x)
  have heac (a b : ℝ) : AbsolutelyContinuousOnInterval e a b :=
    (hda a b).fun_sub (convolutionSlope_locallyAC hj a b)
  have he : ∀ᵐ x, HasDerivAt e (w x) x := by
    filter_upwards [hd,convolution_second_derivative_ae hj] with x hx hcx
    exact (hx.sub hcx).congr_deriv (by dsimp [w]; ring)
  have hwb (x : ℝ) : |w x| ≤ M+‖convolution j‖ := by
    have h := norm_inner_le_norm (𝕜 := ℝ) (Continuum.feature x) (convolution j)
    rw [packing_reproducing, Continuum.feature_norm, one_mul, Real.norm_eq_abs] at h
    exact (abs_sub _ _).trans (add_le_add (hb x) h)
  have hz := homogeneous_solution w e hw heac he _ hwb
  funext x
  exact sub_eq_zero.1 (congrFun hz x)

/-- The positive ground state has a uniform bound, so the pullback of a
bounded solution is again bounded. -/
theorem freeString_pullback_bounded (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x)
    (hc : HasCompactSupport m.value) {f : ℝ → ℝ} (hf : Bornology.IsBounded (range f)) :
    ∃ M : ℝ, ∀ x, |uMinus m hm x * f (coordinate m hm x)| ≤ M := by
  let e := coordinateIso m hm hc
  let u₀ := uMinus m hm
  let u (x : ℝ) := u₀ x * f (e x)
  have hc₀ : 0 < leftCoefficient m hm := (coefficients_pos m hm hc).1
  obtain ⟨F,hF⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1 hf
  let K := ‖groundVector m hm‖/leftCoefficient m hm
  have hb (x : ℝ) : |u x| ≤ K*F := by
    have h₀ := norm_inner_le_norm (𝕜 := ℝ) (Continuum.feature x) (groundVector m hm)
    rw [packing_reproducing, Continuum.feature_norm, one_mul, Real.norm_eq_abs] at h₀
    have h₁ : |f (e x)| ≤ F := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hF (mem_range_self (e x))
    have hK : 0 ≤ K := div_nonneg (norm_nonneg _) hc₀.le
    rw [show u x = u₀ x*f (e x) by rfl, abs_mul]
    refine mul_le_mul ?_ h₁ (abs_nonneg _) hK
    change |ground m hm x / leftCoefficient m hm| ≤ K
    rw [abs_div, abs_of_pos hc₀]
    exact div_le_div_of_nonneg_right h₀ hc₀.le
  exact ⟨K*F,hb⟩

/-- A bounded solution in string coordinates returns an eigenvector of
the weighted kernel. The value of the spectral parameter is fixed by the
potential in the pulled-back equation. -/
theorem freeString_kernelEigen (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x)
    (hc : HasCompactSupport m.value) {τ : ℝ} {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) (hCoeff : coupling m + τ/varpi m hm ≠ 0) :
    ∃ g : m.space,
      m.kernel g = (2/(coupling m+τ/varpi m hm)) • g ∧ stringEigenRep m hm hc g = f := by
  let u₀ := uMinus m hm
  let e := coordinateIso m hm hc
  let u (x : ℝ) := u₀ x * f (e x)
  let a := 2/(coupling m+τ/varpi m hm)
  let j (x : ℝ) := m.value x*(u x/a)
  have ha : a ≠ 0 := div_ne_zero (by norm_num) hCoeff
  have huC : Continuous u :=
    (equation_continuous m (normalized_ground_solutions m hm hc).1).mul
      (hf.differentiable.continuous.comp e.continuous)
  obtain ⟨M,hb⟩ := freeString_pullback_bounded m hm hc hf.bounded
  have hwc : Continuous (fun x => u x/a) := huC.div_const _
  have hwb (x : ℝ) : ‖u x/a‖ ≤ M/|a| := by
    rw [Real.norm_eq_abs, abs_div]
    exact div_le_div_of_nonneg_right (hb x) (abs_nonneg a)
  have hj : Integrable j := by
    simpa only [j,mul_comm] using
      m.integrable.bdd_mul hwc.aestronglyMeasurable (Eventually.of_forall hwb)
  obtain ⟨d,hd,hda,he⟩ := freeString_pullback m hm hc hf
  have hEq : ∀ᵐ x, HasDerivAt d (u x - 2*j x) x := by
    filter_upwards [he] with x hx
    apply hx.congr_deriv
    change (1-(coupling m+τ/varpi m hm)*m.value x)*u x = u x-2*j x
    dsimp only [j,a]
    field_simp [hCoeff]
  have hU := bounded_eq_convolution hj hd hda hEq M hb
  have hg : MemLp (fun x => u x/a) 2 m.measure :=
    MemLp.of_bound hwc.aestronglyMeasurable _ (Eventually.of_forall hwb)
  let g : m.space := hg.toLp _
  have hg_ae : g =ᵐ[m.measure] fun x => u x/a := hg.coeFn_toLp
  have hrep (x : ℝ) : kernelEigenRep m g x = u x := by
    have hx : u x = packingRep (convolution j) x := congrFun hU x
    rw [hx, convolution_rep hj, kernelEigenRep, m.evaluation_adjoint_rep]
    trans ∫ y, exp (-|x-y|)*(u y/a) ∂m.measure
    · apply integral_congr_ae
      filter_upwards [hg_ae] with y hy
      rw [hy]
    · rw [Continuum.PackingDensity.measure,
        integral_withDensity_eq_integral_toReal_smul m.measurable.ennreal_ofReal
          (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change (ENNReal.ofReal (m.value y)).toReal • (exp (-|x-y|)*(u y/a)) =
          exp (-|x-y|)*j y
        rw [ENNReal.toReal_ofReal (m.nonneg y), smul_eq_mul]
        simp only [j]
        ring
  refine ⟨g,?_,?_⟩
  · apply Lp.ext
    have H := m.evaluation_ae (m.evaluation.adjoint g)
    change m.kernel g =ᵐ[m.measure] kernelEigenRep m g at H
    filter_upwards [H,Lp.coeFn_smul a g,hg_ae] with x hx hs hgj
    change (m.kernel g) x = (a • g) x
    rw [hx,hrep,hs]
    change u x = a * g x
    rw [hgj]
    field_simp [ha]
  · funext y
    change kernelEigenRep m g (e.symm y)/u₀ (e.symm y) = f y
    rw [hrep]
    change u₀ (e.symm y) * f (e (e.symm y))/u₀ (e.symm y) = f y
    rw [e.apply_symm_apply]
    have hne := ((normalized_ground_solutions m hm hc).2.2.1 (e.symm y)).1.ne'
    exact mul_div_cancel_left₀ (f y) hne

end
end PersymmetricExtremals.Chains.StringMeasure
