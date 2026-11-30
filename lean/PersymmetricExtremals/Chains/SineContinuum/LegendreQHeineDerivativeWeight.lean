import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineSum
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecificLimits.Normed

/-! The positive series for the differentiated Heine weight. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

def legendreHeineDerivativeWeight (n : ℕ) (s : ℝ) : ℝ := -deriv (legendreHeineG n) s

theorem legendreHeineG_hasDerivAt (n : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (legendreHeineG n) (-legendreHeineDerivativeWeight n s) s := by
  have h : DifferentiableAt ℝ (legendreHeineG n) s := by
    unfold legendreHeineG
    apply DifferentiableAt.div (by fun_prop) (by fun_prop)
    exact (sinh_pos_iff.mpr (by linarith)).ne'
  simpa [legendreHeineDerivativeWeight] using h.hasDerivAt

theorem legendreHeineDerivativeWeight_measurable (n : ℕ) :
    Measurable (legendreHeineDerivativeWeight n) := (measurable_deriv _).neg

private theorem legendreHeineG_exponential (n : ℕ) {s : ℝ} (hs : 0 < s) :
    legendreHeineG n s = 2*exp (-((n:ℝ)+3/2)*s)/(1-exp (-s)) := by
  have hd := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have he₁ : sinh (s/2) = exp (s/2)*(1-exp (-s))/2 := by
    rw [sinh_eq,mul_sub,mul_one,← exp_add,show s/2 + -s = -(s/2) by ring]
  have he₂ : exp (-((n:ℝ)+1)*s) = exp (-((n:ℝ)+3/2)*s)*exp (s/2) := by
    rw [← exp_add,show -((n:ℝ)+3/2)*s+s/2 = -((n:ℝ)+1)*s by ring]
  rw [legendreHeineG,he₁,he₂]
  field_simp [hd.ne',(exp_pos (s/2)).ne']

private theorem legendreHeineDerivativeWeight_exponential (n : ℕ) {s : ℝ} (hs : 0 < s) :
    let a := (n:ℝ)+3/2
    legendreHeineDerivativeWeight n s =
      2*exp (-a*s)*(a/(1-exp (-s))+exp (-s)/(1-exp (-s))^2) := by
  let a := (n:ℝ)+3/2
  let f (t : ℝ) := 2*exp (-a*t)/(1-exp (-t))
  have hd := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have he : f =ᶠ[𝓝 s] legendreHeineG n :=
    (show ∀ᶠ t in 𝓝 s, 0 < t from Ioi_mem_nhds hs).mono
      (fun _ ht => (legendreHeineG_exponential n ht).symm)
  have hN : HasDerivAt (fun t => 2*exp (-a*t)) (2*(exp (-a*s)*(-a))) s := by
    simpa using (((hasDerivAt_id s).const_mul (-a)).exp).const_mul (2:ℝ)
  have hD : HasDerivAt (fun t => 1-exp (-t)) (exp (-s)) s := by
    simpa using ((hasDerivAt_neg s).exp).const_sub (1:ℝ)
  have hF : HasDerivAt f _ s := hN.div hD hd.ne'
  rw [legendreHeineDerivativeWeight,(hF.congr_of_eventuallyEq he.symm).deriv]
  change -((2*(exp (-a*s)*(-a))*(1-exp (-s))-2*exp (-a*s)*exp (-s))/(1-exp (-s))^2) =
    2*exp (-a*s)*(a/(1-exp (-s))+exp (-s)/(1-exp (-s))^2)
  field_simp [hd.ne']
  ring

theorem legendreHeineDerivativeWeight_hasSum (n : ℕ) {s : ℝ} (hs : 0 < s) :
    HasSum (fun j : ℕ => 2*((n:ℝ)+j+3/2)*exp (-((n:ℝ)+j+3/2)*s))
      (legendreHeineDerivativeWeight n s) := by
  let a := (n:ℝ)+3/2
  let q := exp (-s)
  have hq : 0 < q := exp_pos _
  have hq₁ : q < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq.le]
  have hGeo := (hasSum_geometric_of_lt_one hq.le hq₁).mul_left a
  have hWeighted := hasSum_coe_mul_geometric_of_norm_lt_one hqn
  convert ((hGeo.add hWeighted).mul_left (2*exp (-a*s))) using 1
  · funext j
    have he : exp (-((n:ℝ)+j+3/2)*s) = exp (-a*s)*q^j := by
      unfold q
      rw [← exp_nat_mul,← exp_add]
      congr 1
      unfold a
      ring
    rw [he]
    dsimp [a]
    ring
  · simp [legendreHeineDerivativeWeight_exponential n hs,a,q,div_eq_mul_inv]

theorem legendreHeineDerivativeWeight_pos (n : ℕ) {s : ℝ} (hs : 0 < s) :
    0 < legendreHeineDerivativeWeight n s := by
  rw [legendreHeineDerivativeWeight_exponential n hs]
  have hd := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  exact mul_pos (mul_pos two_pos (exp_pos _))
    (add_pos (div_pos (by positivity) hd) (div_pos (exp_pos _) (pow_pos hd 2)))

theorem legendreHeineDerivativeWeight_decay (n : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    legendreHeineDerivativeWeight n t ≤
      exp (-((n:ℝ)+3/2)*(t-s))*legendreHeineDerivativeWeight n s := by
  have h₁ := legendreHeineDerivativeWeight_hasSum n (hs.trans_le hst)
  have h₂ := (legendreHeineDerivativeWeight_hasSum n hs).mul_left (exp (-((n:ℝ)+3/2)*(t-s)))
  rw [← h₁.tsum_eq,← h₂.tsum_eq]
  refine h₁.summable.tsum_le_tsum (fun j => ?_) h₂.summable
  have hDiff := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sub_nonneg.mpr hst)
  have he : -((n:ℝ)+j+3/2)*t ≤ -((n:ℝ)+3/2)*(t-s)+(-((n:ℝ)+j+3/2)*s) := by
    nlinarith only [hDiff]
  have he' := Real.exp_le_exp.mpr he
  rw [exp_add] at he'
  calc
    _ ≤ 2*((n:ℝ)+j+3/2)*(exp (-((n:ℝ)+3/2)*(t-s))*exp (-((n:ℝ)+j+3/2)*s)) :=
      mul_le_mul_of_nonneg_left he' (by positivity)
    _ = _ := by ring

theorem legendreHeineDerivativeWeight_strictAnti (n : ℕ) :
    StrictAntiOn (legendreHeineDerivativeWeight n) (Ioi 0) := by
  intro s hs t _ hst
  have hExp : exp (-((n:ℝ)+3/2)*(t-s)) < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (sub_pos.mpr hst))
  have hLip := mul_lt_mul_of_pos_right hExp (legendreHeineDerivativeWeight_pos n hs)
  rw [one_mul] at hLip
  exact (legendreHeineDerivativeWeight_decay n hs hst.le).trans_lt hLip

theorem legendreHeineDerivativeWeight_integrable (n : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun s => legendreHeineDerivativeWeight n s*legendreHeineKernel u s) (Ioi u) := by
  let a := (n:ℝ)+3/2
  let c := exp (a*u)*legendreHeineDerivativeWeight n u
  have hRate : ((n+1:ℕ):ℝ)+1/2 = a := by
    unfold a
    push_cast
    ring
  have hI := (realLegendreQ_heine (n+1) hu).1
  rw [hRate] at hI
  have hMaj : IntegrableOn (fun s => c*(exp (-a*s)*legendreHeineKernel u s)) (Ioi u) := hI.const_mul c
  have hK : Measurable (legendreHeineKernel u) := by
    have hc : Continuous (fun s : ℝ => 2*cosh s-2*cosh u) := by fun_prop
    exact (continuous_sqrt.comp hc).measurable.inv
  apply hMaj.mono_nonneg ((legendreHeineDerivativeWeight_measurable n).mul hK).aestronglyMeasurable
  · apply (ae_restrict_iff' measurableSet_Ioi).2
    exact ae_of_all _ fun s hs => (mul_pos (legendreHeineDerivativeWeight_pos n (hu.trans hs))
      (legendreHeineKernel_pos hu hs)).le
  · apply (ae_restrict_iff' measurableSet_Ioi).2
    refine ae_of_all _ fun s hs => ?_
    have h := legendreHeineDerivativeWeight_decay n hu hs.le
    change legendreHeineDerivativeWeight n s ≤ exp (-a*(s-u))*legendreHeineDerivativeWeight n u at h
    rw [show -a*(s-u)=a*u+ -a*s by ring,exp_add] at h
    change legendreHeineDerivativeWeight n s*legendreHeineKernel u s ≤
      c*(exp (-a*s)*legendreHeineKernel u s)
    calc
      _ ≤ (exp (a*u)*exp (-a*s)*legendreHeineDerivativeWeight n u)*legendreHeineKernel u s :=
        mul_le_mul_of_nonneg_right h (legendreHeineKernel_pos hu hs).le
      _ = _ := by dsimp [c]; ring

end

end PersymmetricExtremals.Chains.SineContinuum
