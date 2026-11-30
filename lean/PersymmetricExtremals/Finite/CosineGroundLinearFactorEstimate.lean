import PersymmetricExtremals.Finite.CosineGroundGamma
import PersymmetricExtremals.Finite.PositiveLogShift

namespace PersymmetricExtremals.Finite.CosineModel

open Real
noncomputable section

variable {γ d : ℝ}

/-- The first-order term of the linearized ground-state product is telescoping. -/
theorem ground_linear_factor_log_quadratic (hγ : 0<γ) (hd : 0<d) :
    ∃ A > (0:ℝ), ∀ j : ℕ,
      |log (groundLinearFactor γ d j)-(2*γ-1)*(log ((j:ℝ)+2)-log ((j:ℝ)+1))|≤
        A/((j:ℝ)+1)^2 := by
  let a := γ+1/2
  let b := 2*center γ d
  let c := d+1/2
  let K (r : ℝ) := (r-1)^2/(min (1:ℝ) r)^2
  let A := 1+K a+K b+K c+|2*γ-1| * K 2
  have ha : 0<a := by dsimp only [a]; positivity
  have hb : 0<b := by dsimp only [b,center]; positivity
  have hc : 0<c := by dsimp only [c]; positivity
  refine ⟨A,by dsimp only [A,K]; positivity,?_⟩
  intro j
  let u := (j:ℝ)+1
  let f (r : ℝ) := log ((j:ℝ)+r)
  let E (r : ℝ) := f r-f 1-(r-1)/u
  let k := 2*γ-1
  have hP (r : ℝ) (hr : 0<r) : ((j:ℝ)+r)≠0 := (by positivity : 0<(j:ℝ)+r).ne'
  have hF : log (groundLinearFactor γ d j)=f a+f b-f 1-f c := by
    have h : groundLinearFactor γ d j =
        ((j:ℝ)+a)*((j:ℝ)+b)/(((j:ℝ)+1)*((j:ℝ)+c)) := by
      dsimp only [groundLinearFactor,a,b,c]
      rw [add_assoc (j:ℝ) γ,add_assoc (j:ℝ) d]
    rw [h,log_div (mul_ne_zero (hP a ha) (hP b hb)) (mul_ne_zero (hP 1 zero_lt_one) (hP c hc)),
      log_mul (hP a ha) (hP b hb),log_mul (hP 1 zero_lt_one) (hP c hc)]
    dsimp only [f]
    ring
  have hE (r : ℝ) (hr : 0<r) : |E r|≤K r/u^2 := positive_log_shift_remainder hr j
  have hShift : log (groundLinearFactor γ d j)-k*(f 2-f 1)=E a+E b-E c-k*E 2 := by
    rw [hF]
    dsimp only [E,k,a,b,c,center]
    ring
  change |log (groundLinearFactor γ d j)-k*(f 2-f 1)|≤A/u^2
  rw [hShift]
  calc
    _ ≤ |E a|+|E b|+|E c|+|k*E 2| :=
      (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ K a/u^2+K b/u^2+K c/u^2+|k| * (K 2/u^2) := by
      rw [abs_mul]
      exact add_le_add (add_le_add (add_le_add (hE _ ha) (hE _ hb)) (hE _ hc))
        (mul_le_mul_of_nonneg_left (hE _ (by norm_num)) (abs_nonneg _))
    _ ≤ _ := by
      rw [← mul_div_assoc,← add_div,← add_div,← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      dsimp only [A,k]
      linarith

end
end PersymmetricExtremals.Finite.CosineModel
