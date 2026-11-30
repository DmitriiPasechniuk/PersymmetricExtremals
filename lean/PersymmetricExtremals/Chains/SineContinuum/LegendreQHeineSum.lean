import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeine
import PersymmetricExtremals.Chains.SineContinuum.AxisLegendreMode

/-! Consecutive real Legendre functions in the Heine representation. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Real Set

def legendreHeineTransform (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s in Ioi u, g s * legendreHeineKernel u s

def legendreHeineG (n : ℕ) (s : ℝ) : ℝ := exp (-((n:ℝ)+1)*s)/sinh (s/2)

def legendreHeineSumWeight (n : ℕ) (s : ℝ) : ℝ := legendreHeineG n s * sinh s

theorem legendreHeineSumWeight_eq_exps (n : ℕ) {s : ℝ} (hs : 0 < s) :
    legendreHeineSumWeight n s =
      exp (-((n:ℝ)+1/2)*s) + exp (-(((n+1:ℕ):ℝ)+1/2)*s) := by
  have hHalf : 0 < s/2 := by linarith
  have hd := (sinh_pos_iff.mpr hHalf).ne'
  have hSinh := sinh_two_mul (s/2)
  rw [show 2*(s/2)=s by ring] at hSinh
  have h₁ : -((n:ℝ)+1/2)*s = -((n:ℝ)+1)*s + s/2 := by ring
  have h₂ : -(((n+1:ℕ):ℝ)+1/2)*s = -((n:ℝ)+1)*s + -(s/2) := by
    push_cast
    ring
  rw [legendreHeineSumWeight,legendreHeineG,hSinh,cosh_eq,h₁,h₂,exp_add,exp_add]
  field_simp [hd]

theorem realLegendreQ_heine_sum (n : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun s => legendreHeineSumWeight n s * legendreHeineKernel u s) (Ioi u) ∧
      realLegendreQ n (cosh u) + realLegendreQ (n+1) (cosh u) =
        legendreHeineTransform (legendreHeineSumWeight n) u := by
  let f (k : ℕ) (s : ℝ) := exp (-((k:ℝ)+1/2)*s)*legendreHeineKernel u s
  obtain ⟨hI₀,hQ₀⟩ : IntegrableOn (f n) (Ioi u) ∧
      realLegendreQ n (cosh u) = ∫ s in Ioi u, f n s := realLegendreQ_heine n hu
  obtain ⟨hI₁,hQ₁⟩ : IntegrableOn (f (n+1)) (Ioi u) ∧
      realLegendreQ (n+1) (cosh u) = ∫ s in Ioi u, f (n+1) s := realLegendreQ_heine (n+1) hu
  have he (s : ℝ) (hs : s ∈ Ioi u) :
      f n s+f (n+1) s = legendreHeineSumWeight n s*legendreHeineKernel u s := by
    rw [legendreHeineSumWeight_eq_exps n (hu.trans hs),add_mul]
  have hSum : IntegrableOn (fun s => f n s+f (n+1) s) (Ioi u) := hI₀.add hI₁
  refine ⟨hSum.congr_fun he measurableSet_Ioi,?_⟩
  rw [legendreHeineTransform,← setIntegral_congr_fun measurableSet_Ioi he,integral_add hI₀ hI₁,hQ₀,hQ₁]

theorem legendreHeineKernel_pos {u s : ℝ} (hu : 0 < u) (hs : u < s) :
    0 < legendreHeineKernel u s := by
  have hcosh : cosh u < cosh s := cosh_lt_cosh.mpr (by
    simpa only [abs_of_pos hu,abs_of_pos (hu.trans hs)] using hs)
  exact inv_pos.mpr (sqrt_pos.mpr (by linarith))

private theorem heine_integral_pos {u : ℝ} {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi u))
    (hp : ∀ s ∈ Ioi u, 0 < f s) : 0 < ∫ s in Ioi u, f s := by
  have hSupp : Function.support f ∩ Ioi u = Ioi u := inter_eq_right.mpr (fun s hs =>
    Function.mem_support.mpr (hp s hs).ne')
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioi u)] f :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => (hp s hs).le)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hNonneg hi,hSupp,Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem realLegendreQ_cosh_pos (n : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < realLegendreQ n (cosh u) := by
  obtain ⟨hI,hQ⟩ := realLegendreQ_heine n hu
  rw [hQ]
  exact heine_integral_pos hI (fun _ hs => mul_pos (exp_pos _) (legendreHeineKernel_pos hu hs))

theorem realLegendreQ_cosh_next_lt (n : ℕ) {u : ℝ} (hu : 0 < u) :
    realLegendreQ (n+1) (cosh u) < realLegendreQ n (cosh u) := by
  let f (k : ℕ) (s : ℝ) := exp (-((k:ℝ)+1/2)*s)*legendreHeineKernel u s
  obtain ⟨hI₀,hQ₀⟩ : IntegrableOn (f n) (Ioi u) ∧
      realLegendreQ n (cosh u) = ∫ s in Ioi u, f n s := realLegendreQ_heine n hu
  obtain ⟨hI₁,hQ₁⟩ : IntegrableOn (f (n+1)) (Ioi u) ∧
      realLegendreQ (n+1) (cosh u) = ∫ s in Ioi u, f (n+1) s := realLegendreQ_heine (n+1) hu
  have hDifference (s : ℝ) (hs : s ∈ Ioi u) : 0 < f n s-f (n+1) s := by
    have hFrequency : (n:ℝ)+1/2 < ((n+1:ℕ):ℝ)+1/2 := by
      push_cast
      linarith
    have he := exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hFrequency) (hu.trans hs))
    change 0 < exp (-((n:ℝ)+1/2)*s)*legendreHeineKernel u s -
      exp (-(((n+1:ℕ):ℝ)+1/2)*s)*legendreHeineKernel u s
    rw [← sub_mul]
    exact mul_pos (sub_pos.mpr he) (legendreHeineKernel_pos hu hs)
  have hi : IntegrableOn (fun s => f n s-f (n+1) s) (Ioi u) := hI₀.sub hI₁
  have hp := heine_integral_pos hi hDifference
  rw [integral_sub hI₀ hI₁,← hQ₀,← hQ₁] at hp
  exact sub_pos.mp hp

theorem axisLegendreD_factor (n : ℕ) {u : ℝ} (hu : 0 < u) :
    axisLegendreD n u = sinh u * (realLegendreQ n (cosh u)-realLegendreQ (n+1) (cosh u)) *
      (realLegendreQ n (cosh u)+realLegendreQ (n+1) (cosh u)) := by
  rw [axisLegendreD,axisLegendreW_formula n hu,axisLegendreW_formula (n+1) hu]
  ring

theorem axisLegendreD_pos (n : ℕ) {u : ℝ} (hu : 0 < u) : 0 < axisLegendreD n u := by
  rw [axisLegendreD_factor n hu]
  exact mul_pos (mul_pos (sinh_pos_iff.mpr hu) (sub_pos.mpr (realLegendreQ_cosh_next_lt n hu)))
    (add_pos (realLegendreQ_cosh_pos n hu) (realLegendreQ_cosh_pos (n+1) hu))

end

end PersymmetricExtremals.Chains.SineContinuum
