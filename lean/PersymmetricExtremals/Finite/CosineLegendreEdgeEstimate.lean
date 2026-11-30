import PersymmetricExtremals.Finite.CosineLegendreEdgeBounds
import PersymmetricExtremals.Chains.SineContinuum.LegendreGreenLogBounds

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem edge_max_le (hβ : -1 < β) (i : Fin (n+1)) (m : Fin n)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) {K : ℝ}
    (h : ∀ s ∈ legendreEdgeCell β n m, |iteratedDeriv j (legendreEdgeBranch β n i m) s| ≤ K) :
    legendreEdgeMaximum β n i m j ≤ K := by
  obtain ⟨s,hs,he⟩ := (legendreEdgeMaximum_spec hβ i m hj hj').1
  rw [he]
  exact h s hs

private theorem edge_max_nonneg (hβ : -1 < β) (i : Fin (n+1)) (m : Fin n) {j : ℕ}
    (hj : 1 ≤ j) (hj' : j ≤ 3) :
    0 ≤ legendreEdgeMaximum β n i m j := by
  obtain ⟨s,_,he⟩ := (legendreEdgeMaximum_spec hβ i m hj hj').1
  rw [he]
  exact abs_nonneg _

private theorem edge_gradient_max_le (hβ : -1 < β) (i : Fin (n+1)) (m : Fin n)
    {A B D S : ℝ} (hA : 0 ≤ A)
    (hS : ∀ s ∈ legendreEdgeCell β n m, sin s ≤ S)
    (h₁ : legendreEdgeMaximum β n i m 1 ≤ A)
    (h₂ : legendreEdgeMaximum β n i m 2 ≤ B) (h₃ : legendreEdgeMaximum β n i m 3 ≤ D) :
    legendreEdgeWeightSecondMax β n i m ≤ (S*A^2+4*A*B)+2*S*(B^2+A*D) := by
  obtain ⟨x,hx,he⟩ := (legendreEdgeWeightSecondMax_spec hβ i m).1
  rw [he,edgeBranch_gradientWeightSecond hβ i m hx]
  let f := legendreEdgeBranch β n i m
  let p := iteratedDeriv 1 f x
  let q := iteratedDeriv 2 f x
  let r := iteratedDeriv 3 f x
  have hx' := legendreEdgeCell_subset_angular hβ m hx
  have hsin := (sin_pos_of_pos_of_lt_pi hx'.1 hx'.2).le
  have hS' : 0 ≤ S := hsin.trans (hS x hx)
  have hp : |p| ≤ A :=
    ((legendreEdgeMaximum_spec hβ i m (j := 1) (by norm_num) (by norm_num)).2 x hx).trans h₁
  have hq : |q| ≤ B :=
    ((legendreEdgeMaximum_spec hβ i m (j := 2) (by norm_num) (by norm_num)).2 x hx).trans h₂
  have hr : |r| ≤ D :=
    ((legendreEdgeMaximum_spec hβ i m (j := 3) (by norm_num) (by norm_num)).2 x hx).trans h₃
  change |(-sin x*p^2+4*cos x*p*q)+2*sin x*(q^2+p*r)| ≤ _
  calc
    _ ≤ |-sin x*p^2| + |4*cos x*p*q| + |2*sin x| * |q^2+p*r| := by
      rw [← abs_mul (2*sin x)]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ sin x* |p|^2 + 4* |cos x| * |p| * |q| + 2*sin x*(|q|^2+ |p| * |r|) := by
      simp only [abs_mul, abs_pow, abs_neg, abs_of_nonneg hsin,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left ((abs_add_le (q^2) (p*r)).trans_eq
        (by rw [abs_pow,abs_mul])) (by positivity)
    _ ≤ _ := by
      have hP := pow_le_pow_left₀ (abs_nonneg p) hp 2
      have hQ := pow_le_pow_left₀ (abs_nonneg q) hq 2
      have hinner := add_le_add hQ (mul_le_mul hp hr (abs_nonneg r) hA)
      have hfirst := mul_le_mul (hS x hx) hP (sq_nonneg _) hS'
      have hcos : 4* |cos x| ≤ (4:ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one x) (by norm_num)
      have hsecond := mul_le_mul (mul_le_mul hcos hp (abs_nonneg p) (by norm_num)) hq
        (abs_nonneg q) (mul_nonneg (by norm_num) hA)
      have hthird := mul_le_mul
        (mul_le_mul_of_nonneg_left (hS x hx) (show 0 ≤ (2:ℝ) by norm_num))
        hinner (by positivity) (mul_nonneg (by norm_num) hS')
      exact add_le_add (add_le_add hfirst hsecond) hthird

def legendreEdgeSummand (β : ℝ) (n : ℕ) (i : Fin (n+1)) (m : Fin n) : ℝ :=
  let M₁ := legendreEdgeMaximum β n i m 1
  let M₃ := legendreEdgeMaximum β n i m 3
  let z := sin (legendreEdge β n m)
  M₁^2/z+z*M₁*M₃+legendreEdgeWeightSecondMax β n i m

theorem legendreEdgeSummand_le (hβ : -1 < β) (i : Fin (n+1)) (m : Fin n)
    {A B D S d U : ℝ} (hA : 0 ≤ A)
    (hS : ∀ s ∈ legendreEdgeCell β n m, sin s ≤ S)
    (hd : 0 < d) (hlo : d ≤ sin (legendreEdge β n m))
    (hup : sin (legendreEdge β n m) ≤ U)
    (h₁ : legendreEdgeMaximum β n i m 1 ≤ A)
    (h₂ : legendreEdgeMaximum β n i m 2 ≤ B) (h₃ : legendreEdgeMaximum β n i m 3 ≤ D) :
    legendreEdgeSummand β n i m ≤ A^2/d+U*A*D+((S*A^2+4*A*B)+2*S*(B^2+A*D)) := by
  let z := sin (legendreEdge β n m)
  have hz : 0 < z := hd.trans_le hlo
  have hn₁ := edge_max_nonneg hβ i m (j := 1) (by norm_num) (by norm_num)
  have hn₃ := edge_max_nonneg hβ i m (j := 3) (by norm_num) (by norm_num)
  have hu : 0 ≤ U := hz.le.trans hup
  have he := pow_le_pow_left₀ hn₁ h₁ 2
  have hdiv := (div_le_div_of_nonneg_right he hz.le).trans
    (div_le_div_of_nonneg_left (sq_nonneg A) hd hlo)
  have hm := mul_le_mul (mul_le_mul hup h₁ hn₁ hu) h₃ hn₃ (mul_nonneg hu hA)
  exact add_le_add (add_le_add hdiv hm) (edge_gradient_max_le hβ i m hA hS h₁ h₂ h₃)

theorem linear_lower_sin {s : ℝ} (hs : s ∈ Icc (0:ℝ) π) :
    (2/π)*min s (π-s) ≤ sin s := by
  by_cases h : s ≤ π/2
  · rw [min_eq_left (by linarith only [h])]
    exact mul_le_sin hs.1 h
  · rw [min_eq_right (by linarith only [not_le.mp h]),← sin_pi_sub]
    exact mul_le_sin (sub_nonneg.mpr hs.2) (by linarith only [not_le.mp h])

end
end PersymmetricExtremals.Finite.CosineModel
