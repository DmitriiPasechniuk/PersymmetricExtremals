import PersymmetricExtremals.Jacobi.AppendixGaussWeightFormula
import PersymmetricExtremals.Jacobi.AppendixPowerProfileMass
import PersymmetricExtremals.Jacobi.AppendixJacobiDerivativeRates

namespace PersymmetricExtremals

open Real Set Polynomial
noncomputable section

/-- The reciprocal derivative weight in the Gauss–Jacobi weight formula. -/
def appendixGaussDerivativeWeight {β : ℝ} (hβ : -1<β) {n : ℕ} (i : Fin (n+1)) : ℝ :=
  let z := (articleNodes β hβ (n+1)).value i
  let P := Jacobi.classical (-1/2) β (n+1)
  |P.derivative.eval z|⁻¹ ^ 2/(1-z^2)

theorem gauss_derivative_weight_profile {β : ℝ} (hβ : -1<β) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      let N := (n:ℝ)+1
      let v := (appendixFarIndex i:ℝ)/N
      let F := (1/N)*v^(2*β+1)
      c*F≤appendixGaussDerivativeWeight hβ i ∧ appendixGaussDerivativeWeight hβ i≤C*F := by
  obtain ⟨a,b,ha,hb,hAngle⟩ := appendix_half_angle_factors hβ
  obtain ⟨c,C,hc,hC,hDerivative⟩ := appendix_reciprocal_derivative_profile hβ
  let a' := c/(2*b^2)
  let b' := C/(2*a^2)
  have ha' : 0<a' := by dsimp only [a']; positivity
  have hb' : 0<b' := by dsimp only [b']; positivity
  refine ⟨a'^2,b'^2,sq_pos_of_pos ha',sq_pos_of_pos hb',?_⟩
  intro n i
  let N := (n:ℝ)+1
  let u := ((i.val:ℝ)+1)/N
  let v := (appendixFarIndex i:ℝ)/N
  let t := edgeAngle hβ i
  let z := (articleNodes β hβ (n+1)).value i
  let d := |(Jacobi.classical (-1/2) β (n+1)).derivative.eval z|⁻¹
  let q := β+1/2
  let F := v^q/sqrt N
  let ν := appendixNodeWeightProfile β n i
  have hN : 0<N := by dsimp only [N]; positivity
  have hu : 0<u := by dsimp only [u]; positivity
  have hv : 0<v := by
    dsimp only [v]
    exact div_pos (by exact_mod_cast appendixFarIndex_pos i) hN
  have ht := (edgeAngle_properties hβ i).1
  have hs : 0<sin t := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hz : cos t=z := (edgeAngle_properties hβ i).2
  have hsin : sin t=2*sin (t/2)*cos (t/2) := by
    have H := sin_two_mul (t/2)
    rwa [show 2*(t/2)=t by ring] at H
  have hsin2 : (sin t)^2=1-z^2 := by rw [←hz]; exact sin_sq t
  obtain ⟨hs₀,hs₁,hc₀,hc₁⟩ := hAngle n i
  have hs₀' : a*u≤sin (t/2) := (by dsimp only [u]; ring : a*u=a*((i.val:ℝ)+1)/N).trans_le hs₀
  have hs₁' : sin (t/2)≤b*u := hs₁.trans_eq (by dsimp only [u]; ring)
  have hc₀' : a*v≤cos (t/2) := (by dsimp only [v]; ring : a*v=a*(appendixFarIndex i:ℝ)/N).trans_le hc₀
  have hc₁' : cos (t/2)≤b*v := hc₁.trans_eq (by dsimp only [v]; ring)
  have hsin' : sin t=2*(sin (t/2)*cos (t/2)) := hsin.trans (mul_assoc _ _ _)
  have hLow : 2*a^2*(u*v)≤sin t := by
    rw [hsin',show 2*a^2*(u*v)=2*((a*u)*(a*v)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hs₀' hc₀' (mul_nonneg ha.le hv.le)
      ((mul_nonneg ha.le hu.le).trans hs₀')) (show (0:ℝ)≤2 by norm_num)
  have hUp : sin t≤2*b^2*(u*v) := by
    rw [hsin',show 2*b^2*(u*v)=2*((b*u)*(b*v)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hs₁' hc₁'
      ((mul_nonneg ha.le hv.le).trans hc₀') (mul_nonneg hb.le hu.le)) (show (0:ℝ)≤2 by norm_num)
  have hF : 0<F := div_pos (rpow_pos_of_pos hv _) (sqrt_pos.mpr hN)
  have hFν : sqrt N*ν=(u*v)*F := by
    have hS : 0<sqrt N := sqrt_pos.mpr hN
    have he : sqrt N/N=1/sqrt N := (div_eq_div_iff hN.ne' hS.ne').mpr
      (by nlinarith only [sq_sqrt hN.le])
    change sqrt N*((1/N)*u*v^(β+3/2))=(u*v)*(v^q/sqrt N)
    rw [show β+3/2=q+1 by dsimp only [q]; ring,rpow_add_one hv.ne']
    calc
      _ = (sqrt N/N)*(u*v*v^q) := by ring
      _ = _ := by rw [he]; ring
  have hF₂ : F^2=(1/N)*v^(2*β+1) := by
    dsimp only [F]
    rw [div_pow,sq_sqrt hN.le,show 2*β+1=q*2 by dsimp only [q]; ring,
      rpow_mul hv.le,rpow_two]
    ring
  obtain ⟨hd₀,hd₁⟩ := hDerivative n i
  have hd₀' : c*((u*v)*F)≤d := by
    rw [←hFν,←mul_assoc]
    exact hd₀
  have hd₁' : d≤C*((u*v)*F) := by
    rw [←hFν,←mul_assoc]
    exact hd₁
  have hD₀ : a'*F≤d/sin t := by
    apply (le_div_iff₀ hs).mpr
    calc
      _ ≤ (a'*F)*(2*b^2*(u*v)) := mul_le_mul_of_nonneg_left hUp (by positivity)
      _ = c*((u*v)*F) := by dsimp only [a']; field_simp [hb.ne']
      _ ≤ _ := hd₀'
  have hD₁ : d/sin t≤b'*F := by
    apply (div_le_iff₀ hs).mpr
    calc
      _ ≤ C*((u*v)*F) := hd₁'
      _ = (b'*F)*(2*a^2*(u*v)) := by dsimp only [b']; field_simp [ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hLow (by positivity)
  have hY : appendixGaussDerivativeWeight hβ i=(d/sin t)^2 := by
    rw [div_pow,hsin2]
    rfl
  change a'^2*((1/N)*v^(2*β+1))≤appendixGaussDerivativeWeight hβ i ∧
    appendixGaussDerivativeWeight hβ i≤b'^2*((1/N)*v^(2*β+1))
  rw [hY,←hF₂,←mul_pow,←mul_pow]
  exact ⟨pow_le_pow_left₀ (by positivity) hD₀ 2,
    pow_le_pow_left₀ (by dsimp only [d]; positivity) hD₁ 2⟩

/-- Uniform derivative estimate for the Christoffel numbers at the Jacobi nodes. -/
theorem gauss_jacobi_weights {β : ℝ} (hβ : -1<β) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      let z := (articleNodes β hβ (n+1)).value i
      let P := Jacobi.classical (-1/2) β (n+1)
      let F := (1-z^2)⁻¹*|P.derivative.eval z|⁻¹ ^ 2
      c*F≤appendixGaussJacobiWeight hβ i ∧ appendixGaussJacobiWeight hβ i≤C*F := by
  obtain ⟨a,b,ha,hb,hProfile⟩ := gauss_derivative_weight_profile hβ
  let q := 2*β+1
  let l := min 1 (1/(q+1))
  let u := max 1 (1/(q+1))
  have hq : -1<q := by dsimp only [q]; linarith only [hβ]
  have hRecip : 0<1/(q+1) := one_div_pos.mpr (by linarith only [hq])
  have hl : 0<l := lt_min zero_lt_one hRecip
  have hu : 0<u := zero_lt_one.trans_le (le_max_left _ _)
  let I := ∫ x in (-1:ℝ)..1, (1-x)^(-1/2:ℝ)*(1+x)^β
  have hI (n : ℕ) : I=∑ i : Fin (n+1), appendixGaussJacobiWeight hβ i := by
    have H := gauss_jacobi_exactness hβ n 1 (by simp)
    simpa only [eval_one,mul_one] using H
  have hI₀ : 0<I := by
    rw [hI 0]
    exact Finset.sum_pos (fun i _ => (appendix_gauss_jacobi_weight_square hβ i).1)
      Finset.univ_nonempty
  refine ⟨I/(b*u),I/(a*l),by positivity,by positivity,?_⟩
  intro n i
  obtain ⟨A,hA,hX⟩ := appendix_gauss_weight_exact_ratio hβ n
  let Y (j : Fin (n+1)) := appendixGaussDerivativeWeight hβ j
  have hYZ (j : Fin (n+1)) : 0≤Y j := by
    obtain ⟨h₀,h₁⟩ := Jacobi.nodes_interval (by norm_num : (-1:ℝ)< -1/2) hβ j
    let z := (articleNodes β hβ (n+1)).value j
    have hz : 0<1-z^2 := by
      change -1<z at h₀
      change z<1 at h₁
      have hZ : 0<(1+z)*(1-z) := mul_pos (by linarith only [h₀]) (sub_pos.mpr h₁)
      nlinarith only [hZ]
    exact div_nonneg (sq_nonneg _) hz.le
  have hL (j : Fin (n+1)) : appendixGaussJacobiWeight hβ j=A*Y j := by
    let z := (articleNodes β hβ (n+1)).value j
    let d := (Jacobi.classical (-1/2) β (n+1)).derivative.eval z
    have hD : d≠0 := Jacobi.classical_simple_roots (by norm_num) hβ n j
    obtain ⟨h₀,h₁⟩ := Jacobi.nodes_interval (by norm_num : (-1:ℝ)< -1/2) hβ j
    change -1<z at h₀
    change z<1 at h₁
    have hz : 0<1-z^2 := by
      have h := mul_pos (show 0<1+z by linarith only [h₀]) (sub_pos.mpr h₁)
      nlinarith only [h]
    have hEq : appendixGaussJacobiWeight hβ j*(1-z^2)*d^2=A := hX j
    change appendixGaussJacobiWeight hβ j=A*(|d|⁻¹ ^ 2/(1-z^2))
    rw [inv_pow, sq_abs,←hEq]
    field_simp [hz.ne',hD]
  have hMass : I=A*(∑ j, Y j) := by
    rw [hI n,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hL j
  let N := (n:ℝ)+1
  let F (j : Fin (n+1)) := (1/N)*((appendixFarIndex j:ℝ)/N)^q
  obtain ⟨hMin,hMax⟩ := appendix_power_profile_mass hq n
  have hLo : a*l≤∑ j, Y j := by
    calc
      _ ≤ a*(∑ j, F j) := mul_le_mul_of_nonneg_left hMin ha.le
      _ = ∑ j, a*F j := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun j _ => (hProfile n j).1
  have hUp : (∑ j, Y j)≤b*u := by
    calc
      _ ≤ ∑ j, b*F j := Finset.sum_le_sum fun j _ => (hProfile n j).2
      _ = b*(∑ j, F j) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hMax hb.le
  have hAL : I/(b*u)≤A := (div_le_iff₀ (by positivity)).mpr
    (hMass ▸ mul_le_mul_of_nonneg_left hUp hA.le)
  have hAU : A≤I/(a*l) := (le_div_iff₀ (by positivity)).mpr
    (hMass ▸ mul_le_mul_of_nonneg_left hLo hA.le)
  have hY' : Y i=(1-((articleNodes β hβ (n+1)).value i)^2)⁻¹*
      |(Jacobi.classical (-1/2) β (n+1)).derivative.eval ((articleNodes β hβ (n+1)).value i)|⁻¹ ^ 2 := by
    dsimp only [Y,appendixGaussDerivativeWeight]
    rw [div_eq_mul_inv,mul_comm]
  dsimp only
  rw [←hY',hL]
  exact ⟨mul_le_mul_of_nonneg_right hAL (hYZ i),mul_le_mul_of_nonneg_right hAU (hYZ i)⟩

end
end PersymmetricExtremals
