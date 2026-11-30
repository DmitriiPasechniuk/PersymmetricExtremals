import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace PersymmetricExtremals.Chains.SineContinuum

open Set MeasureTheory
noncomputable section

theorem integral_weighted_cauchy {a b : ℝ} {w f : ℝ → ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 ≤ w x)
    (hmass : 0 < ∫ x in a..b, w x) :
    (∫ x in a..b, w x*f x)^2 ≤
      (∫ x in a..b, w x)*(∫ x in a..b, w x*(f x)^2) := by
  let A := ∫ x in a..b, w x
  let B := ∫ x in a..b, w x*f x
  let C := ∫ x in a..b, w x*(f x)^2
  let r := B/A
  have hA : 0 < A := hmass
  have hnon : 0 ≤ ∫ x in a..b, w x*(f x-r)^2 :=
    intervalIntegral.integral_nonneg hab (fun _ hx => mul_nonneg (hpos _ hx) (sq_nonneg _))
  have hC : IntervalIntegrable (fun x => w x*(f x)^2) volume a b :=
    (hw.mul (hf.pow 2)).intervalIntegrable_of_Icc hab
  have hB' : IntervalIntegrable (fun x => (2*r)*(w x*f x)) volume a b :=
    ((continuousOn_const (c := 2*r)).mul (hw.mul hf)).intervalIntegrable_of_Icc hab
  have hA' : IntervalIntegrable (fun x => r^2*w x) volume a b :=
    ((continuousOn_const (c := r^2)).mul hw).intervalIntegrable_of_Icc hab
  have he : (fun x => w x*(f x-r)^2) =
      (fun x => (w x*(f x)^2-(2*r)*(w x*f x))+r^2*w x) := by funext x; ring
  rw [he,intervalIntegral.integral_add (hC.sub hB') hA',
    intervalIntegral.integral_sub hC hB',intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hnon
  change 0 ≤ C-(2*r)*B+r^2*A at hnon
  have heq : C-(2*r)*B+r^2*A = C-B^2/A := by
    dsimp only [r]
    field_simp [hA.ne']
    ring
  rw [heq] at hnon
  change B^2 ≤ A*C
  simpa only [mul_comm C A] using (div_le_iff₀ hA).mp (sub_nonneg.mp hnon)

end
end PersymmetricExtremals.Chains.SineContinuum
