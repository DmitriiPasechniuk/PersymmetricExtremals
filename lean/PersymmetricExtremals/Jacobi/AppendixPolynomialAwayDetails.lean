import PersymmetricExtremals.Jacobi.AppendixPolynomialEndpointDetails

namespace PersymmetricExtremals

open Real Set Polynomial PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The interior geometry at the node-error and endpoint-distance scales. -/
theorem appendix_interior_oriented_geometry {β : ℝ} (hβ : -1<β) :
    ∃ K c C D : ℝ, 1≤K ∧ 0<c ∧ 0<C ∧ 0<D ∧
      ∀ n : ℕ, ∀ i : Fin (n+1), K<(appendixPairEdgeIndex i:ℝ) →
      ∀ x∈uIcc ((shiftedNodes hβ n).value i) ((articleNodes β hβ (n+1)).value i),
      let N := (n:ℝ)+1
      let κ := (appendixPairEdgeIndex i:ℝ)
      let t := κ/N
      let φ := appendixOrientedAngle β i
      let y := appendixOrientedValue β i x
      |y-cos φ|≤D/(N^2*κ) ∧
      c*t^2≤1-cos φ ∧ 1-cos φ≤C*t^2 ∧
      ∃ θ∈Icc (0:ℝ) (3*π/4), cos θ=y ∧ c*t≤θ ∧ θ≤C*t := by
  obtain ⟨D,hD,hNear⟩ := appendix_oriented_near_model hβ
  obtain ⟨a,b,ha,hb,hAngle⟩ := appendix_oriented_angle_scale hβ
  let q := (2/(3*π))^2/16
  let K := max (|β|+4) (max (1:ℝ) (D/(q*a^2)))
  let c := min (a/2) (2*(a/π)^2)
  let C := max (9*b/8) (b^2/2)
  have hq : 0<q := by dsimp only [q]; positivity
  have hK₁ : 1≤K := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨K,c,C,D,hK₁,lt_min (by positivity) (by positivity),
    (by positivity : 0<9*b/8).trans_le (le_max_left _ _),hD,?_⟩
  intro n i hCut x hx
  let N := (n:ℝ)+1
  let κ := (appendixPairEdgeIndex i:ℝ)
  let t := κ/N
  let φ := appendixOrientedAngle β i
  let y := appendixOrientedValue β i x
  have hN : 0<N := by dsimp only [N]; positivity
  have hκ₁ : 1≤κ := hK₁.trans hCut.le
  have hκ : 0<κ := zero_lt_one.trans_le hκ₁
  have ht : 0<t := div_pos hκ hN
  have hκN : κ≤N := by dsimp only [κ,N]; exact_mod_cast appendixPairEdgeIndex_le_size i
  have hφMax : φ≤2*π/3 :=
    appendix_oriented_angle_upper hβ i ((le_max_left _ _).trans (hCut.le.trans hκN))
  obtain ⟨hAngleL,hAngleU⟩ := hAngle n i
  change a*t≤φ at hAngleL
  change φ≤b*t at hAngleU
  have hφ : 0<φ := (mul_pos ha ht).trans_le hAngleL
  have hCos : 1-cos φ=2*sin (φ/2)^2 := by
    have H := cos_two_mul_eq_one_sub (φ/2)
    rw [show 2*(φ/2)=φ by ring] at H
    rw [H]
    ring
  have hSinLo : (a/π)*t≤sin (φ/2) := by
    calc
      _ = (1/π)*(a*t) := by ring
      _ ≤ (1/π)*φ := mul_le_mul_of_nonneg_left hAngleL (by positivity)
      _ = (2/π)*(φ/2) := by ring
      _ ≤ _ := mul_le_sin (by positivity) (by linarith only [hφMax,pi_pos])
  have hSinUp : sin (φ/2)≤(b*t)/2 :=
    (sin_le (by positivity)).trans (div_le_div_of_nonneg_right hAngleU (by norm_num))
  have hSin : 0≤sin (φ/2) := (by positivity : 0≤(a/π)*t).trans hSinLo
  have hGapL : c*t^2≤1-cos φ := by
    rw [hCos]
    calc
      _ ≤ (2*(a/π)^2)*t^2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = 2*((a/π)*t)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSinLo 2) (by norm_num)
  have hGapU : 1-cos φ≤C*t^2 := by
    rw [hCos]
    calc
      _ ≤ 2*((b*t)/2)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSin hSinUp 2) (by norm_num)
      _ = (b^2/2)*t^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hNear' : |y-cos φ|≤D/(N^2*κ) := hNear n i x hx
  have hDκ : D≤(q*a^2)*κ := by
    rw [mul_comm]
    apply (div_le_iff₀ (mul_pos hq (sq_pos_of_pos ha))).mp
    exact (le_max_right _ _).trans ((le_max_right _ _).trans hCut.le)
  have hKCube : κ≤κ^3 := by
    have H : 1≤κ^2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hκ₁ 2
    exact (le_mul_of_one_le_right hκ.le H).trans_eq (by ring)
  have hNear'' : |y-cos φ|≤q*φ^2 := by
    refine hNear'.trans ?_
    calc
      _ ≤ q*(a*t)^2 := by
        apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hN) hκ)).mpr
        calc
          _ ≤ (q*a^2)*κ^3 := hDκ.trans (mul_le_mul_of_nonneg_left hKCube (by positivity))
          _ = _ := by dsimp only [t]; field_simp [hN.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hAngleL 2) hq.le
  obtain ⟨θ,hθ,hCosθ,hL,hU⟩ := cosine_interior_angle_of_near hφ hφMax hNear''
  refine ⟨hNear',hGapL,hGapU,θ,hθ,hCosθ,?_,?_⟩
  · calc
      _ ≤ (a/2)*t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le
      _ = (a*t)/2 := by ring
      _ ≤ φ/2 := div_le_div_of_nonneg_right hAngleL (by norm_num)
      _ ≤ _ := hL
  · calc
      _ ≤ 9*φ/8 := hU
      _ ≤ 9*(b*t)/8 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hAngleU (by norm_num)) (by norm_num)
      _ = (9*b/8)*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le

theorem appendix_cosine_spectral_derivative (P : ℝ[X]) {θ : ℝ}
    (hθ : θ∈Icc (0:ℝ) (3*π/4)) (hθ₀ : 0<θ) :
    |P.derivative.eval (cos θ)|=|deriv (fun t : ℝ => P.eval (cos t)) θ|/sin θ := by
  have hSin : 0<sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith only [pi_pos,hθ.2])
  have hChain : deriv (fun t : ℝ => P.eval (cos t)) θ=P.derivative.eval (cos θ)*(-sin θ) :=
    ((P.hasDerivAt (cos θ)).comp θ (Real.hasDerivAt_cos θ)).deriv
  rw [hChain,abs_mul,abs_neg,abs_of_pos hSin,mul_div_cancel_right₀ _ hSin.ne']

theorem appendix_unscale_polynomial_bounds {N κ γ C u v : ℝ} (hN : 0<N) (hκ : 0<κ)
    (hu : (κ/N)^γ*u≤C) (hv : (κ/N)^γ*v≤C*N^2/κ) :
    u≤C*(κ/N)^(-γ) ∧ v≤C*N*(κ/N)^(-γ-1) := by
  let t := κ/N
  have ht : 0<t := div_pos hκ hN
  have hP : 0<t^γ := rpow_pos_of_pos ht _
  have hF : t*N=κ := by dsimp only [t]; field_simp [hN.ne']
  change u≤C*t^(-γ) ∧ v≤C*N*t^(-γ-1)
  constructor
  · rw [rpow_neg ht.le,← div_eq_mul_inv]
    exact (le_div_iff₀ hP).mpr (by rwa [mul_comm])
  · calc
      _ ≤ (C*N^2/κ)/(t^γ) := (le_div_iff₀ hP).mpr (by rwa [mul_comm])
      _ = C*N*t^(-γ-1) := by
        rw [show -γ-1= -(γ+1) by ring,rpow_neg ht.le,rpow_add ht,rpow_one,← hF]
        field_simp [hN.ne',ht.ne',hP.ne']

end
end PersymmetricExtremals
