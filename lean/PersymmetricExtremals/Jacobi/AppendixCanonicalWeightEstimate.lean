import PersymmetricExtremals.Jacobi.AppendixWeightProfileMass
import PersymmetricExtremals.Jacobi.AppendixWeightLogSum

namespace PersymmetricExtremals

open Real Set Polynomial PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel
noncomputable section

variable {β : ℝ} {n : ℕ}

/-- Reciprocal derivatives of the classical Jacobi polynomial give the
same normalized probabilities as the monic spectral polynomial. -/
theorem appendix_canonical_weight_classical_derivative (hβ : -1 < β) (i : Fin (n+1)) :
    let S := articleNodes β hβ (n+1)
    let P := Jacobi.classical (-1/2) β (n+1)
    let f (j : Fin (n+1)) := |P.derivative.eval (S.value j)|⁻¹
    (spectralWeights S (persymmetricJacobi β hβ n)).val i=f i/(∑ j, f j) := by
  dsimp only
  let S := articleNodes β hβ (n+1)
  let P := Jacobi.classical (-1/2) β (n+1)
  let f (j : Fin (n+1)) := |P.derivative.eval (S.value j)|⁻¹
  let g (j : Fin (n+1)) := |S.polynomial.derivative.eval (S.value j)|⁻¹
  let b := |P.leadingCoeff|⁻¹
  have hP : P≠0 := by
    intro h
    have he : P.eval 1=Jacobi.endpointBinomial (-1/2) (n+1) := Jacobi.classical_one _ _ _
    rw [h,eval_zero] at he
    exact (Jacobi.endpointBinomial_pos (by norm_num) (n+1)).ne' he.symm
  have hb : 0<b := inv_pos.mpr (abs_pos.mpr (leadingCoeff_ne_zero.mpr hP))
  have hpol : P=C P.leadingCoeff*S.polynomial :=
    Jacobi.classical_eq_nodes_polynomial (by norm_num) hβ (n+1)
  have hfg (j : Fin (n+1)) : f j=b*g j := by
    have h := congrArg (fun q : ℝ[X] => q.derivative.eval (S.value j)) hpol
    change P.derivative.eval (S.value j)=
      (C P.leadingCoeff*S.polynomial).derivative.eval (S.value j) at h
    rw [derivative_C_mul,eval_mul,eval_C] at h
    dsimp only [f,g,b]
    rw [h,abs_mul,mul_inv_rev,mul_comm]
  have hs : (∑ j, f j)=b*S.derivativeNormalizer := by
    simp_rw [hfg]
    rw [← Finset.mul_sum]
    rfl
  change (spectralWeights S (reconstructFiber S S.persymmetricWeights)).val i=f i/(∑ j, f j)
  rw [spectralWeights_reconstruct,hfg,hs]
  change g i/S.derivativeNormalizer=(b*g i)/(b*S.derivativeNormalizer)
  field_simp [hb.ne',S.derivativeNormalizer_pos.ne']

theorem appendix_canonical_weight_profile (hβ : -1 < β) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      let S := articleNodes β hβ (n+1)
      let ν := appendixNodeWeightProfile β n i
      let w := (spectralWeights S (persymmetricJacobi β hβ n)).val i
      c*ν≤w ∧ w≤C*ν := by
  obtain ⟨a,ha,hMass⟩ := appendix_weight_profile_mass hβ
  obtain ⟨L,U,hL,hU,hD⟩ := appendix_reciprocal_derivative_profile hβ
  refine ⟨L/U,U/(L*a),div_pos hL hU,div_pos hU (mul_pos hL ha),?_⟩
  intro n i
  dsimp only
  let k := (n:ℝ)+1
  let s := sqrt k
  let ν := appendixNodeWeightProfile β n
  let P := Jacobi.classical (-1/2) β (n+1)
  let S := articleNodes β hβ (n+1)
  let f (j : Fin (n+1)) := |P.derivative.eval (S.value j)|⁻¹
  let Z := ∑ j, f j
  have hs : 0<s := sqrt_pos.mpr (by dsimp [k]; positivity)
  obtain ⟨hl,hu⟩ := hMass n
  have hf (j : Fin (n+1)) : L*s*ν j≤f j ∧ f j≤U*s*ν j := hD n j
  have hZl : L*s*a≤Z := by
    calc
      _ ≤ (L*s)*(∑ j, ν j) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = ∑ j, L*s*ν j := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun j _ => (hf j).1)
  have hZu : Z≤U*s := by
    calc
      _ ≤ ∑ j, U*s*ν j := Finset.sum_le_sum (fun j _ => (hf j).2)
      _ = (U*s)*(∑ j, ν j) := (Finset.mul_sum _ _ _).symm
      _ ≤ (U*s)*1 := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := mul_one _
  have hZ : 0<Z := (by positivity : 0<L*s*a).trans_le hZl
  have hν : 0<ν i := appendixNodeWeightProfile_pos β n i
  have hfp : 0<f i := (mul_pos (mul_pos hL hs) hν).trans_le (hf i).1
  rw [appendix_canonical_weight_classical_derivative hβ i]
  change (L/U)*ν i≤f i/Z ∧ f i/Z≤(U/(L*a))*ν i
  constructor
  · calc
      _ = (L*s*ν i)/(U*s) := by field_simp [hU.ne',hs.ne']
      _ ≤ f i/(U*s) := div_le_div_of_nonneg_right (hf i).1 (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hfp.le hZ hZu
  · calc
      _ ≤ f i/(L*s*a) := div_le_div_of_nonneg_left hfp.le (by positivity) hZl
      _ ≤ (U*s*ν i)/(L*s*a) := div_le_div_of_nonneg_right (hf i).2 (by positivity)
      _ = _ := by field_simp [hL.ne',ha.ne',hs.ne']

/-- Uniform positive upper and lower bounds for the comparison
gap products. -/
theorem appendix_gap_ratio_uniform (hβ : -1 < β) :
    ∃ D > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let θ := (shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i
      exp (-D)≤θ ∧ θ≤exp D := by
  obtain ⟨A,hA,hBound⟩ := appendix_weight_log_sum hβ
  refine ⟨2*A,by positivity,?_⟩
  intro n i
  dsimp only
  let S := articleNodes β hβ (n+1)
  let S₀ := shiftedNodes hβ n
  let K := min ((i.val:ℝ)+1) (appendixFarIndex i:ℝ)
  let θ := S₀.gapRatio S i
  have hK : 1≤K := by
    refine le_min (le_add_of_nonneg_left (Nat.cast_nonneg _)) ?_
    exact_mod_cast appendixFarIndex_pos i
  have hK' : 0<K := zero_lt_one.trans_le hK
  have hθ : 0<θ := by
    dsimp only [θ]
    rw [S₀.gapRatio_eq]
    exact div_pos (S₀.gapProduct_pos i) (S.gapProduct_pos i)
  have hLog : log (2+K)≤2*K^2 := by
    have h := log_le_sub_one_of_pos (show 0<2+K by positivity)
    have hh := mul_le_mul_of_nonneg_right hK hK'.le
    nlinarith only [h,hh,hK]
  have hA' : |log θ|≤2*A := by
    calc
      _ ≤ A*log (2+K)/K^2 := hBound n i
      _ ≤ A*(2*K^2)/K^2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLog hA.le) (sq_nonneg _)
      _ = _ := by field_simp [hK'.ne']
  obtain ⟨h₁,h₂⟩ := abs_le.mp hA'
  exact ⟨by simpa only [exp_log hθ] using exp_le_exp.mpr h₁,
    by simpa only [exp_log hθ] using exp_le_exp.mpr h₂⟩

/-- Lemma A.9 for the affine comparison and target weights. -/
theorem appendix_cosine_and_canonical_weight_profiles (hβ : -1 < β) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      let S := articleNodes β hβ (n+1)
      let ν := appendixNodeWeightProfile β n i
      let w₀ := (spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).val i
      let w := (spectralWeights S (persymmetricJacobi β hβ n)).val i
      c*ν≤w₀ ∧ w₀≤C*ν ∧ c*ν≤w ∧ w≤C*ν := by
  obtain ⟨L,U,hL,hU,hTarget⟩ := appendix_canonical_weight_profile hβ
  obtain ⟨D,hD,hGap⟩ := appendix_gap_ratio_uniform hβ
  let a := exp (-D)/exp D
  let b := exp D/exp (-D)
  let c := min (L/b) L
  let C := max (U/a) U
  have ha : 0<a := by dsimp only [a]; positivity
  have hb : 0<b := by dsimp only [b]; positivity
  have hc : 0<c := lt_min (div_pos hL hb) hL
  have hC : 0<C := hU.trans_le (le_max_right _ _)
  refine ⟨c,C,hc,hC,?_⟩
  intro n i
  dsimp only
  let S := articleNodes β hβ (n+1)
  let S₀ := shiftedNodes hβ n
  let ν := appendixNodeWeightProfile β n i
  let w₀ := (spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).val
  let w := (spectralWeights S (persymmetricJacobi β hβ n)).val
  let θ (j : Fin (n+1)) := S₀.gapRatio S j
  let W (j : Fin (n+1)) := w₀ j*θ j
  let Z := ∑ j, W j
  have hw₀ (j : Fin (n+1)) : 0<w₀ j :=
    (spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).property.1 j
  have hsum : (∑ j, w₀ j)=1 :=
    (spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).property.2
  have hθ (j : Fin (n+1)) : exp (-D)≤θ j ∧ θ j≤exp D := hGap n j
  have hl : exp (-D)≤Z := by
    calc
      _ = exp (-D)*(∑ j, w₀ j) := by rw [hsum,mul_one]
      _ = ∑ j, exp (-D)*w₀ j := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun j _ => by
        dsimp only [W]
        rw [mul_comm (exp (-D))]
        exact mul_le_mul_of_nonneg_left (hθ j).1 (hw₀ j).le)
  have hu : Z≤exp D := by
    calc
      _ ≤ ∑ j, exp D*w₀ j := Finset.sum_le_sum (fun j _ => by
        dsimp only [W]
        rw [mul_comm (exp D)]
        exact mul_le_mul_of_nonneg_left (hθ j).2 (hw₀ j).le)
      _ = exp D*(∑ j, w₀ j) := (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [hsum,mul_one]
  have hZ : 0<Z := (exp_pos _).trans_le hl
  have hWeight : w i=W i/Z := by
    have hh : w i=Z⁻¹*W i := cosine_spectral_weights_reweighted hβ i
    rw [hh,div_eq_mul_inv,mul_comm]
  have hRatio : a*w₀ i≤w i ∧ w i≤b*w₀ i := by
    rw [hWeight]
    constructor
    · calc
        _ = (w₀ i*exp (-D))/exp D := by dsimp only [a]; ring
        _ ≤ (w₀ i*exp (-D))/Z := div_le_div_of_nonneg_left
          (mul_nonneg (hw₀ i).le (exp_pos _).le) hZ hu
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hθ i).1 (hw₀ i).le) hZ.le
    · have hW : 0≤W i :=
        mul_nonneg (hw₀ i).le ((exp_pos _).le.trans (hθ i).1)
      calc
        _ ≤ W i/exp (-D) := div_le_div_of_nonneg_left hW (exp_pos _) hl
        _ ≤ (w₀ i*exp D)/exp (-D) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hθ i).2 (hw₀ i).le) (exp_pos _).le
        _ = _ := by dsimp only [b]; ring
  obtain ⟨hwl,hwu⟩ := hTarget n i
  have hν : 0<ν := appendixNodeWeightProfile_pos β n i
  have hModelL : (L/b)*ν≤w₀ i := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hb).mpr (by simpa only [mul_comm] using hwl.trans hRatio.2)
  have hModelU : w₀ i≤(U/a)*ν := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hRatio.1.trans hwu)
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hν.le).trans hModelL,
    hModelU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hν.le),
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hν.le).trans hwl,
    hwu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hν.le)⟩

end
end PersymmetricExtremals
