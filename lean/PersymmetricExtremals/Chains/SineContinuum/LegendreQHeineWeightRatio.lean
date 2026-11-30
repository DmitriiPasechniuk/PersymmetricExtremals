import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineDerivativeWeight
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Consecutive ratios of the two weights in the Heine representation. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Filter Real Set
open scoped Topology

/-- The real hyperbolic cotangent. -/
def heineCoth (s : ℝ) : ℝ := cosh s / sinh s

theorem heineCoth_gt_one {s : ℝ} (hs : 0 < s) : 1 < heineCoth s := by
  apply (lt_div_iff₀ (sinh_pos_iff.mpr hs)).2
  rw [one_mul]
  apply sub_pos.mp
  rw [cosh_sub_sinh]
  exact exp_pos _

theorem heineCoth_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt heineCoth (1-heineCoth s^2) s := by
  have hd := (sinh_pos_iff.mpr hs).ne'
  have h : HasDerivAt heineCoth ((sinh s*sinh s-cosh s*cosh s)/sinh s^2) s :=
    (hasDerivAt_cosh s).div (hasDerivAt_sinh s) hd
  convert h using 1
  unfold heineCoth
  field_simp [hd]

theorem heineCoth_strictAnti : StrictAntiOn heineCoth (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0:ℝ))
  · exact fun s hs => (heineCoth_hasDerivAt hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    rw [(heineCoth_hasDerivAt hs).deriv]
    have hc := heineCoth_gt_one hs
    nlinarith only [mul_pos (sub_pos.mpr hc) (show 0 < heineCoth s+1 by linarith)]

theorem legendreHeineSumWeight_eq_cosh (n : ℕ) {s : ℝ} (hs : 0 < s) :
    legendreHeineSumWeight n s = exp (-((n:ℝ)+1)*s)*(2*cosh (s/2)) := by
  have h := sinh_two_mul (s/2)
  rw [show 2*(s/2)=s by ring] at h
  rw [legendreHeineSumWeight,legendreHeineG,h]
  field_simp [(sinh_pos_iff.mpr (show 0 < s/2 by linarith)).ne']

theorem legendreHeineSumWeight_pos (n : ℕ) {s : ℝ} (hs : 0 < s) :
    0 < legendreHeineSumWeight n s := by
  rw [legendreHeineSumWeight_eq_cosh n hs]
  exact mul_pos (exp_pos _) (mul_pos two_pos (cosh_pos _))

theorem legendreHeineSumWeight_ratio (n : ℕ) {s : ℝ} (hs : 0 < s) :
    legendreHeineSumWeight (n+1) s / legendreHeineSumWeight n s = exp (-s) := by
  rw [legendreHeineSumWeight_eq_cosh (n+1) hs,legendreHeineSumWeight_eq_cosh n hs,
    show -(((n+1:ℕ):ℝ)+1)*s = -((n:ℝ)+1)*s+(-s) by push_cast; ring,exp_add]
  field_simp [(exp_pos (-((n:ℝ)+1)*s)).ne',(cosh_pos (s/2)).ne']

theorem legendreHeineSumWeight_ratio_strictAnti (n : ℕ) :
    StrictAntiOn (fun s => legendreHeineSumWeight (n+1) s / legendreHeineSumWeight n s) (Ioi 0) := by
  intro s hs t ht hst
  dsimp only
  rw [legendreHeineSumWeight_ratio n hs,legendreHeineSumWeight_ratio n ht]
  exact exp_lt_exp.mpr (neg_lt_neg hst)

theorem legendreHeineDerivativeWeight_eq_coth (n : ℕ) {s : ℝ} (hs : 0 < s) :
    legendreHeineDerivativeWeight n s =
      (((n:ℝ)+1)+heineCoth (s/2)/2) * legendreHeineG n s := by
  have hHalf : 0 < s/2 := by linarith
  have hd := (sinh_pos_iff.mpr hHalf).ne'
  have hExp : HasDerivAt (fun t => exp (-((n:ℝ)+1)*t))
      (exp (-((n:ℝ)+1)*s)*(-((n:ℝ)+1))) s := by
    simpa using ((hasDerivAt_id s).const_mul (-((n:ℝ)+1))).exp
  have hSinh : HasDerivAt (fun t : ℝ => sinh (t/2)) (cosh (s/2)/2) s := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id s).div_const (2:ℝ)).sinh
  have h : HasDerivAt (legendreHeineG n) _ s := hExp.div hSinh hd
  rw [legendreHeineDerivativeWeight,h.deriv,legendreHeineG,heineCoth]
  field_simp [hd]
  ring

theorem legendreHeineDerivativeWeight_ratio (n : ℕ) {s : ℝ} (hs : 0 < s) :
    legendreHeineDerivativeWeight (n+1) s / legendreHeineDerivativeWeight n s =
      exp (-s)*(((n:ℝ)+2+heineCoth (s/2)/2)/((n:ℝ)+1+heineCoth (s/2)/2)) := by
  have hHalf : 0 < s/2 := by linarith
  have hB : 0 < (n:ℝ)+1+heineCoth (s/2)/2 := by
    have := heineCoth_gt_one hHalf
    positivity
  rw [legendreHeineDerivativeWeight_eq_coth (n+1) hs,legendreHeineDerivativeWeight_eq_coth n hs]
  unfold legendreHeineG
  push_cast
  rw [show -((n:ℝ)+1+1)*s = -((n:ℝ)+1)*s+(-s) by ring,exp_add]
  field_simp [hB.ne',(exp_pos (-((n:ℝ)+1)*s)).ne',(sinh_pos_iff.mpr hHalf).ne']
  ring

theorem legendreHeineDerivativeWeight_log_ratio_hasDerivAt (n : ℕ) {s : ℝ} (hs : 0 < s) :
    let c := heineCoth (s/2)
    HasDerivAt (fun t => log (legendreHeineDerivativeWeight (n+1) t /
      legendreHeineDerivativeWeight n t))
      (-1+(c^2-1)/(4*((n:ℝ)+1+c/2)*((n:ℝ)+2+c/2))) s := by
  let c (t : ℝ) := heineCoth (t/2)
  let a (t : ℝ) := (n:ℝ)+2+c t/2
  let b (t : ℝ) := (n:ℝ)+1+c t/2
  have hPos (t : ℝ) (ht : 0 < t) : 0 < a t ∧ 0 < b t := by
    have h := heineCoth_gt_one (show 0 < t/2 by linarith)
    dsimp [a,b,c]
    exact ⟨by positivity,by positivity⟩
  have hC : HasDerivAt c ((1-c s^2)/2) s := by
    simpa [c,Function.comp_def,div_eq_mul_inv] using
      (heineCoth_hasDerivAt (show 0 < s/2 by linarith)).comp s ((hasDerivAt_id s).div_const 2)
  have hQuarter : (1-c s^2)/2/2 = (1-c s^2)/4 := by ring
  have hA : HasDerivAt a ((1-c s^2)/4) s := by
    rw [← hQuarter]
    exact (hC.div_const (2:ℝ)).const_add ((n:ℝ)+2)
  have hB : HasDerivAt b ((1-c s^2)/4) s := by
    rw [← hQuarter]
    exact (hC.div_const (2:ℝ)).const_add ((n:ℝ)+1)
  have hD := ((hasDerivAt_neg s).add (hA.log (hPos s hs).1.ne')).sub
    (hB.log (hPos s hs).2.ne')
  have hEq : (fun t => -t+log (a t)-log (b t)) =ᶠ[𝓝 s]
      fun t => log (legendreHeineDerivativeWeight (n+1) t / legendreHeineDerivativeWeight n t) :=
    (show ∀ᶠ t in 𝓝 s, 0 < t from Ioi_mem_nhds hs).mono (fun t ht => by
      change -t+log (a t)-log (b t) = log (legendreHeineDerivativeWeight (n+1) t / legendreHeineDerivativeWeight n t)
      rw [legendreHeineDerivativeWeight_ratio n ht]
      change -t+log (a t)-log (b t) = log (exp (-t)*(a t/b t))
      rw [log_mul (exp_pos _).ne' (div_pos (hPos t ht).1 (hPos t ht).2).ne',log_exp,
        log_div (hPos t ht).1.ne' (hPos t ht).2.ne']
      ring)
  convert hD.congr_of_eventuallyEq hEq.symm using 1
  change -1+(c s^2-1)/(4*b s*a s) =
    -1+((1-c s^2)/4)/(a s)-((1-c s^2)/4)/(b s)
  have hDiff : a s = b s+1 := by dsimp [a,b]; ring
  rw [hDiff]
  field_simp [(hPos s hs).2.ne',show b s+1 ≠ 0 by linarith [(hPos s hs).2]]
  ring

theorem legendreHeineDerivativeWeight_log_ratio_bound (n : ℕ) {s : ℝ} (hs : 0 < s) :
    let c := heineCoth (s/2)
    (-1+(c^2-1)/(4*((n:ℝ)+1+c/2)*((n:ℝ)+2+c/2)) < -1+(c^2-1)/c^2) ∧
      (-1+(c^2-1)/c^2 < 0) := by
  let c := heineCoth (s/2)
  have hc : 1 < c := heineCoth_gt_one (by linarith)
  have hc₀ : 0 < c := zero_lt_one.trans hc
  have hNum : 0 < c^2-1 := by
    nlinarith only [mul_pos (sub_pos.mpr hc) (show 0 < c+1 by positivity)]
  have hDen : c^2 < 4*((n:ℝ)+1+c/2)*((n:ℝ)+2+c/2) := by
    have h := mul_pos (show 0 < 2*((n:ℝ)+1) by positivity) (show 0 < c+2*((n:ℝ)+2) by positivity)
    have h' := mul_pos hc₀ (show 0 < 2*((n:ℝ)+2) by positivity)
    nlinarith only [h,h']
  refine ⟨?_,?_⟩
  · linarith only [div_lt_div_of_pos_left hNum (pow_pos hc₀ 2) hDen]
  · have h := (div_lt_one (pow_pos hc₀ 2)).2 (show c^2-1 < c^2 by linarith)
    linarith

theorem legendreHeineDerivativeWeight_ratio_strictAnti (n : ℕ) :
    StrictAntiOn (fun s => legendreHeineDerivativeWeight (n+1) s /
      legendreHeineDerivativeWeight n s) (Ioi 0) := by
  let r (s : ℝ) := legendreHeineDerivativeWeight (n+1) s / legendreHeineDerivativeWeight n s
  have h : StrictAntiOn (fun s => log (r s)) (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi (0:ℝ))
    · exact fun s hs => (legendreHeineDerivativeWeight_log_ratio_hasDerivAt n hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      change deriv (fun x => log (r x)) s < 0
      rw [(legendreHeineDerivativeWeight_log_ratio_hasDerivAt n hs).deriv]
      exact (legendreHeineDerivativeWeight_log_ratio_bound n hs).1.trans
        (legendreHeineDerivativeWeight_log_ratio_bound n hs).2
  intro s hs t ht hst
  have hR (x : ℝ) (hx : 0 < x) : 0 < r x := div_pos
    (legendreHeineDerivativeWeight_pos (n+1) hx) (legendreHeineDerivativeWeight_pos n hx)
  exact (log_lt_log_iff (hR t ht) (hR s hs)).mp (h hs ht hst)

end

end PersymmetricExtremals.Chains.SineContinuum
