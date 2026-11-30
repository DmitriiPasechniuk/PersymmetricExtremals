import PersymmetricExtremals.Jacobi.AppendixPolynomialBounds

namespace PersymmetricExtremals

open Real Set Metric Polynomial PersymmetricExtremals.Finite.CosineModel
noncomputable section

theorem appendix_oriented_exponent_pos {β : ℝ} (hβ : -1<β) {n : ℕ} (i : Fin (n+1)) :
    0<appendixOrientedExponent β i := by
  unfold appendixOrientedExponent
  split_ifs
  · norm_num
  · exact betaRight_pos hβ

theorem appendix_other_exponent_pos {β : ℝ} (hβ : -1<β) {n : ℕ} (i : Fin (n+1)) :
    0<appendixOtherExponent β i := by
  unfold appendixOtherExponent
  split_ifs
  · exact betaRight_pos hβ
  · norm_num

theorem appendix_endpoint_exponent_sum (β : ℝ) {n : ℕ} (i : Fin (n+1)) :
    appendixOrientedExponent β i+appendixOtherExponent β i=1/2+betaRight β := by
  unfold appendixOrientedExponent appendixOtherExponent
  split_ifs
  · rfl
  · exact add_comm _ _

theorem appendix_endpoint_exponent_le (β : ℝ) {n : ℕ} (i : Fin (n+1)) :
    appendixOrientedExponent β i≤max (1/2) (betaRight β) := by
  unfold appendixOrientedExponent
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The square-root profile of A.9, stated in terms of the model weight. -/
theorem appendix_model_weight_power_profile {β : ℝ} (hβ : -1<β) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      let N := (n:ℝ)+1
      let t := (appendixPairEdgeIndex i:ℝ)/N
      let γ := appendixOrientedExponent β i
      c*t^(2*γ)≤N*appendixPolynomialWeight hβ i ∧
        N*appendixPolynomialWeight hβ i≤C*t^(2*γ) := by
  obtain ⟨c,C,hc,hC,hW⟩ := appendix_polynomial_weight_profile hβ
  refine ⟨c^2,C^2,sq_pos_of_pos hc,sq_pos_of_pos hC,?_⟩
  intro n i
  let N := (n:ℝ)+1
  let t := (appendixPairEdgeIndex i:ℝ)/N
  let γ := appendixOrientedExponent β i
  let w := appendixPolynomialWeight hβ i
  have hN : 0<N := by dsimp only [N]; positivity
  have ht : 0≤t := by dsimp only [t]; positivity
  have hw : 0<w := (Finite.spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).property.1 i
  have hPow : (t^γ)^2=t^(2*γ) := by rw [← rpow_mul_natCast ht]; congr 1; push_cast; ring
  obtain ⟨hLo,hUp⟩ := hW n i
  change c*t^γ≤sqrt (N*w) at hLo
  change sqrt (N*w)≤C*t^γ at hUp
  have h₁ := pow_le_pow_left₀ (mul_nonneg hc.le (rpow_nonneg ht _)) hLo 2
  have h₂ := pow_le_pow_left₀ (sqrt_nonneg _) hUp 2
  rw [mul_pow,hPow,sq_sqrt (mul_nonneg hN.le hw.le)] at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- The centers within a fixed number of either edge admit a uniform disc budget. -/
theorem appendix_endpoint_disc_budget {β : ℝ} (hβ : -1<β) (K : ℝ) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1), (appendixPairEdgeIndex i:ℝ)≤K →
      ∀ x∈uIcc ((shiftedNodes hβ n).value i) ((articleNodes β hβ (n+1)).value i),
      let N := (n:ℝ)+1
      let γ := appendixOrientedExponent β i
      let d := appendixOtherExponent β i
      let y := appendixOrientedValue β i x
      ∀ z∈closedBall (y:ℂ) (1/N^2), ‖z-(topNode n γ d:ℂ)‖≤C/N^2 := by
  obtain ⟨A,hA,hNear⟩ := appendix_oriented_near_model hβ
  obtain ⟨a,B,ha,hB,hAngle⟩ := appendix_oriented_angle_scale hβ
  let G := max (1/2) (betaRight β)
  let H := G*π/min (1:ℝ) (1/2+betaRight β)
  let C := 1+A+(B*K)^2/2+H^2/2
  have hG : 0<G := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _)
  have hdβ := betaRight_pos hβ
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n i hi x hx
  dsimp only
  intro z hz
  let N := (n:ℝ)+1
  let κ := (appendixPairEdgeIndex i:ℝ)
  let φ := appendixOrientedAngle β i
  let y := appendixOrientedValue β i x
  let γ := appendixOrientedExponent β i
  let d := appendixOtherExponent β i
  let e := γ*step n γ d
  have hγ : 0<γ := appendix_oriented_exponent_pos hβ i
  have hd : 0<d := appendix_other_exponent_pos hβ i
  have hN : 0<N := by dsimp only [N]; positivity
  have hκ₁ : 1≤κ := by dsimp only [κ]; exact_mod_cast Nat.succ_le_of_lt (appendixPairEdgeIndex_pos i)
  have hκ : 0<κ := zero_lt_one.trans_le hκ₁
  have hAngleUp : φ≤B*(κ/N) := (hAngle n i).2
  have hφ : 0<φ := (mul_pos ha (div_pos hκ hN)).trans_le (hAngle n i).1
  have hφN : φ*N≤B*K := by
    refine (mul_le_mul_of_nonneg_right hAngleUp hN.le).trans ?_
    rw [show B*(κ/N)*N=B*κ by field_simp [hN.ne']]
    exact mul_le_mul_of_nonneg_left hi hB.le
  have he : 0<e := mul_pos hγ (step_pos hγ hd)
  have heN : e*N≤H := by
    have hs := cosine_envelope_step_mul hγ hd (n := n) (m := n) le_rfl
    change N*step n γ d≤π/min (1:ℝ) (γ+d) at hs
    rw [show γ+d=1/2+betaRight β from appendix_endpoint_exponent_sum β i] at hs
    calc
      _ = γ*(N*step n γ d) := by dsimp only [e]; ring
      _ ≤ G*(π/min (1:ℝ) (1/2+betaRight β)) :=
        mul_le_mul (appendix_endpoint_exponent_le β i) hs
          (mul_nonneg hN.le (step_pos hγ hd).le) hG.le
      _ = _ := by dsimp only [H]; rw [mul_div_assoc]
  have hY : |y-cos φ| *N^2≤A := by
    calc
      _ ≤ (A/(N^2*κ))*N^2 := mul_le_mul_of_nonneg_right (hNear n i x hx) (sq_nonneg _)
      _ = A/κ := by field_simp [hN.ne',hκ.ne']
      _ ≤ A := div_le_self hA.le hκ₁
  have hCos (u : ℝ) : |cos u-1|≤u^2/2 := by
    simpa only [cos_zero,sin_zero,zero_mul,sub_zero] using appendix_cos_taylor_bound 0 u
  have hTriangle : |y-topNode n γ d|≤ (|y-cos φ|+|cos φ-1|)+|cos e-1| := by
    change |y-cos e|≤_
    rw [show y-cos e=((y-cos φ)+(cos φ-1))-(cos e-1) by ring]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hGeo : |y-topNode n γ d| *N^2≤A+(B*K)^2/2+H^2/2 := by
    refine (mul_le_mul_of_nonneg_right hTriangle (sq_nonneg _)).trans ?_
    have H₁ := mul_le_mul_of_nonneg_right (hCos φ) (sq_nonneg N)
    have H₂ := mul_le_mul_of_nonneg_right (hCos e) (sq_nonneg N)
    have H₃ := pow_le_pow_left₀ (mul_nonneg hφ.le hN.le) hφN 2
    have H₄ := pow_le_pow_left₀ (mul_nonneg he.le hN.le) heN 2
    nlinarith only [hY,H₁,H₂,H₃,H₄]
  let top : ℂ := topNode n γ d
  have hz' : ‖z-(y:ℂ)‖≤1/N^2 := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have hNorm := norm_add_le (z-(y:ℂ)) ((y:ℂ)-top)
  rw [show z-(y:ℂ)+((y:ℂ)-top)=z-top by ring,
    show ‖(y:ℂ)-top‖=|y-topNode n γ d| by
      dsimp only [top]; rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]] at hNorm
  change ‖z-top‖≤C/N^2
  apply (le_div_iff₀ (sq_pos_of_pos hN)).mpr
  have H₀ := mul_le_mul_of_nonneg_right (hNorm.trans (add_le_add hz' le_rfl)) (sq_nonneg N)
  have H₁ : (1/N^2)*N^2=1 := by field_simp [hN.ne']
  dsimp only [C]
  nlinarith only [H₀,H₁,hGeo]

/-- The endpoint form of the weight profile, when the nearest index is bounded. -/
theorem appendix_endpoint_weight_scale {β : ℝ} (hβ : -1<β) {K : ℝ} (hK : 1≤K) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, ∀ i : Fin (n+1), (appendixPairEdgeIndex i:ℝ)≤K →
      let N := (n:ℝ)+1
      let γ := appendixOrientedExponent β i
      c*N^(-1-2*γ)≤appendixPolynomialWeight hβ i ∧
        appendixPolynomialWeight hβ i≤C*N^(-1-2*γ) := by
  obtain ⟨c,C,hc,hC,hW⟩ := appendix_model_weight_power_profile hβ
  let G := max (1/2) (betaRight β)
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  refine ⟨c,C*K^(2*G),hc,mul_pos hC (rpow_pos_of_pos hK₀ _),?_⟩
  intro n i hi
  let N := (n:ℝ)+1
  let κ := (appendixPairEdgeIndex i:ℝ)
  let γ := appendixOrientedExponent β i
  let w := appendixPolynomialWeight hβ i
  have hN : 0<N := by dsimp only [N]; positivity
  have hκ₁ : 1≤κ := by dsimp only [κ]; exact_mod_cast Nat.succ_le_of_lt (appendixPairEdgeIndex_pos i)
  have hκ : 0<κ := zero_lt_one.trans_le hκ₁
  have hγ : 0<γ := appendix_oriented_exponent_pos hβ i
  have hγG : γ≤G := appendix_endpoint_exponent_le β i
  have hPow₁ : 1≤κ^(2*γ) := one_le_rpow hκ₁ (by positivity)
  have hPow₂ : κ^(2*γ)≤K^(2*G) :=
    (rpow_le_rpow hκ.le hi (by positivity)).trans
      (rpow_le_rpow_of_exponent_le hK (mul_le_mul_of_nonneg_left hγG (by norm_num)))
  obtain ⟨hLo,hUp⟩ := hW n i
  change c*(κ/N)^(2*γ)≤N*w at hLo
  change N*w≤C*(κ/N)^(2*γ) at hUp
  rw [div_rpow hκ.le hN.le] at hLo hUp
  have hDecay : N^(-1-2*γ)=(N^(2*γ))⁻¹/N := by
    rw [show -1-2*γ= -(1+2*γ) by ring,rpow_neg hN.le,rpow_add hN,rpow_one,mul_inv_rev,div_eq_mul_inv]
  have hEq (M : ℝ) : N*(M*N^(-1-2*γ))=M/N^(2*γ) := by
    rw [hDecay]
    field_simp [hN.ne', (rpow_pos_of_pos hN (2*γ)).ne']
  constructor
  · apply le_of_mul_le_mul_left _ hN
    rw [hEq]
    calc
      _ = c*(1/N^(2*γ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hPow₁ (rpow_nonneg hN.le _)) hc.le).trans hLo
  · apply le_of_mul_le_mul_left _ hN
    rw [hEq]
    exact (hUp.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hPow₂ (rpow_nonneg hN.le _)) hC.le)).trans_eq (by ring)

end
end PersymmetricExtremals
