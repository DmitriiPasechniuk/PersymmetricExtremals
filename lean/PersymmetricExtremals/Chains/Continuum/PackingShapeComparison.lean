import PersymmetricExtremals.Chains.Continuum.PackingTopComparison
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace PersymmetricExtremals.Chains.Continuum

open Real Set

noncomputable section

/-- The rational second-order term in the normalized spectral shape. -/
def packingShapeRemainder (t : ℝ) : ℝ := t^2/(1-t)

theorem packingShapeRemainder_derivative {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/8)) :
    HasDerivAt packingShapeRemainder ((2*t-t^2)/(1-t)^2) t ∧
      (2*t-t^2)/(1-t)^2 ≤ 2*t/(1-1/8)^2 := by
  have ht₀ : 0≤t := ht.1
  have hn : 1-t≠0 := by linarith only [ht.2]
  have hden : (1-1/8:ℝ)^2≤(1-t)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [ht.2]) 2
  refine ⟨?_,?_⟩
  · have h := ((hasDerivAt_id t).pow 2).div ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)) hn
    convert h using 1 <;> first | rfl | funext x | (norm_num [id]; ring)
  · calc
      _ ≤ 2*t/(1-t)^2 := div_le_div_of_nonneg_right (by linarith only [sq_nonneg t]) (sq_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden

/-- The exact split of the transformed levels into the linear and quadratic terms. -/
theorem packingShape_transform {t : ℝ} (ht : t<1) :
    t/(1-t)=t+packingShapeRemainder t := by
  unfold packingShapeRemainder
  field_simp [show 1-t≠0 by linarith only [ht]]
  ring

/-- The level and quadratic remainder errors on the common spectral interval. -/
theorem packingShapeLevel_errors {x y ε : ℝ} (hx : x ∈ Icc (0:ℝ) (1/8))
    (hy : y ∈ Icc (0:ℝ) (1/8)) (he : |sqrt x-sqrt y|≤ε) :
    |x-y|≤ε*(sqrt x+sqrt y) ∧
    |packingShapeRemainder x-packingShapeRemainder y|≤2*ε*(sqrt x+sqrt y)^2 ∧
    (sqrt x+sqrt y)^2≤2*(x+y) ∧
    |x/(1-x)-y/(1-y)|≤2*ε*(sqrt x+sqrt y) := by
  let R := sqrt x+sqrt y
  have hR : 0≤R := add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hxs : (sqrt x)^2=x := sq_sqrt hx.1
  have hys : (sqrt y)^2=y := sq_sqrt hy.1
  have hR2 : R^2≤2*(x+y) := by
    dsimp [R]
    nlinarith only [hxs,hys,sq_nonneg (sqrt x-sqrt y)]
  have hε : 0≤ε := (abs_nonneg _).trans he
  have hd₁ : 7/8≤1-x := by linarith only [hx.2]
  have hd₂ : 7/8≤1-y := by linarith only [hy.2]
  have hd₁' : 0<1-x := (by norm_num : (0:ℝ)<7/8).trans_le hd₁
  have hd₂' : 0<1-y := (by norm_num : (0:ℝ)<7/8).trans_le hd₂
  have hd : 1/2≤(1-x)*(1-y) := (by norm_num : (1/2:ℝ)≤(7/8)*(7/8)).trans
    (mul_le_mul hd₁ hd₂ (by norm_num) hd₁'.le)
  have hden : 0<(1-x)*(1-y) := mul_pos hd₁' hd₂'
  have hdiff : |x-y|≤ε*R := by
    rw [show x-y=(sqrt x-sqrt y)*R by dsimp [R]; nlinarith only [hxs,hys],abs_mul,abs_of_nonneg hR]
    exact mul_le_mul_of_nonneg_right he hR
  have hT : x/(1-x)-y/(1-y)=(x-y)/((1-x)*(1-y)) := by
    field_simp [hd₁'.ne',hd₂'.ne']
    ring
  have hF : packingShapeRemainder x-packingShapeRemainder y=
      (x-y)*(x+y-x*y)/((1-x)*(1-y)) := by
    unfold packingShapeRemainder
    field_simp [hd₁'.ne',hd₂'.ne']
    ring
  have hxy : 0≤x*y := mul_nonneg hx.1 hy.1
  have hxy' : 0≤x+y-x*y := by
    have hh := mul_nonneg hx.1 hd₂'.le
    nlinarith only [hh,hy.1]
  have hroot (z : ℝ) (hz : z ∈ Icc (0:ℝ) (1/8)) : z≤sqrt z := by
    have hz₁ : z≤1 := hz.2.trans (by norm_num)
    calc
      z = sqrt z*sqrt z := (by simpa only [pow_two] using (sq_sqrt hz.1).symm)
      _ ≤ sqrt z*1 := mul_le_mul_of_nonneg_left (by
        simpa only [sqrt_one] using sqrt_le_sqrt hz₁) (sqrt_nonneg _)
      _ = _ := mul_one _
  have hsum : x+y-x*y≤R := by dsimp [R]; linarith only [hxy,hroot x hx,hroot y hy]
  refine ⟨hdiff,?_,hR2,?_⟩
  · rw [hF,abs_div,abs_mul,abs_of_nonneg hxy',abs_of_pos hden]
    have htop := mul_le_mul hdiff hsum hxy' (mul_nonneg hε hR)
    calc
      _ ≤ ((ε*R)*R)/(1/2) := div_le_div₀ (by positivity) htop (by norm_num) hd
      _ = _ := by ring
  · rw [hT,abs_div,abs_of_pos hden]
    calc
      _ ≤ (ε*R)/(1/2) := div_le_div₀ (by positivity) hdiff (by norm_num) hd
      _ = _ := by ring

end
end PersymmetricExtremals.Chains.Continuum
