import PersymmetricExtremals.Finite.CosineEndpointPolynomialBounds
import PersymmetricExtremals.Finite.CosineInteriorAngles

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set Polynomial
noncomputable section

/-- Put the endpoint and interior estimates on the same indexed scale. -/
theorem cosine_model_scaled_polynomial_bounds {γ d : ℝ} (hγ : 0<γ) (hd : 0<d)
    (B : ℝ) {T a : ℝ} (ha : 0<a) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ m : Fin (n+1), (m.val:ℝ)≤((n:ℝ)+1)/2+1 →
      ∀ y κ : ℝ, 0<κ →
      let N := (n:ℝ)+1
      let t := κ/N
      ((κ≤T ∧ |y-topNode n γ d| * N^2≤B) ∨
        ∃ θ∈Icc (0:ℝ) (3*π/4), cos θ=y ∧ a*t≤θ) →
      let p := modelPolynomial n γ d hγ hd m
      t^γ*|p.eval y|≤C ∧ t^γ*|p.derivative.eval y|≤C*N^2/κ := by
  obtain ⟨E,hE,hEnd⟩ := cosine_model_endpoint_disk hγ hd B
  obtain ⟨I,hI,hInt⟩ := cosine_model_interior_polynomial hγ hd
  let J := I*(a^γ)⁻¹
  let C := max (max (E*T^γ) (E*T^(γ+1))) (max J (J/a))
  have hJ : 0<J := mul_pos hI (inv_pos_of_pos (rpow_pos_of_pos ha _))
  have hEC₁ : E*T^γ≤C := (le_max_left _ _).trans (le_max_left _ _)
  have hEC₂ : E*T^(γ+1)≤C := (le_max_right _ _).trans (le_max_left _ _)
  have hJC₁ : J≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hJC₂ : J/a≤C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hJ.trans_le hJC₁,?_⟩
  intro n m hm y κ hκ
  dsimp only
  intro hCase
  let N := (n:ℝ)+1
  let t := κ/N
  let p := modelPolynomial n γ d hγ hd m
  have hN : 0<N := by dsimp only [N]; positivity
  have ht : 0<t := div_pos hκ hN
  have hScale : t^γ*N^γ=κ^γ := by
    rw [← mul_rpow ht.le hN.le,show t*N=κ by dsimp only [t]; field_simp [hN.ne']]
  rcases hCase with ⟨hκT,hBudget⟩|⟨θ,hθ,hCos,hScaleθ⟩
  · obtain ⟨_,hV,hD⟩ := hEnd n m hm y hBudget
    have hTV : κ^γ≤T^γ := rpow_le_rpow hκ.le hκT hγ.le
    have hTD : κ^(γ+1)≤T^(γ+1) := rpow_le_rpow hκ.le hκT (by positivity)
    change t^γ*|p.eval y|≤C ∧ t^γ*|p.derivative.eval y|≤C*N^2/κ
    constructor
    · calc
        _ ≤ t^γ*(E*N^γ) := mul_le_mul_of_nonneg_left hV (rpow_nonneg ht.le _)
        _ = E*κ^γ := by rw [mul_left_comm,hScale]
        _ ≤ E*T^γ := mul_le_mul_of_nonneg_left hTV hE.le
        _ ≤ _ := hEC₁
    · have hNum : t^γ*|p.derivative.eval y|≤E*N^2*κ^γ := by
        calc
          _ ≤ t^γ*(E*N^(2+γ)) := mul_le_mul_of_nonneg_left hD (rpow_nonneg ht.le _)
          _ = E*N^2*(t^γ*N^γ) := by rw [rpow_add hN,rpow_two]; ring
          _ = _ := by rw [hScale]
      apply (le_div_iff₀ hκ).mpr
      calc
        _ ≤ (E*N^2*κ^γ)*κ := mul_le_mul_of_nonneg_right hNum hκ.le
        _ = (E*κ^(γ+1))*N^2 := by rw [rpow_add hκ,rpow_one]; ring
        _ ≤ (E*T^(γ+1))*N^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTD hE.le) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hEC₂ (sq_nonneg _)
  · have hθ₀ : 0<θ := (mul_pos ha ht).trans_le hScaleθ
    have hP : t^γ*θ^(-γ)≤(a^γ)⁻¹ := by
      rw [rpow_neg hθ₀.le,← div_eq_mul_inv,← one_div]
      apply (div_le_div_iff₀ (rpow_pos_of_pos hθ₀ _) (rpow_pos_of_pos ha _)).mpr
      rw [one_mul,mul_comm (t^γ),← mul_rpow ha.le ht.le]
      exact rpow_le_rpow (mul_nonneg ha.le ht.le) hScaleθ hγ.le
    obtain ⟨hV,hD⟩ := hInt n m hm θ hθ hθ₀
    change |p.eval (cos θ)|≤I*θ^(-γ) at hV
    change |p.derivative.eval (cos θ)|≤I*N*θ^(-γ)/θ at hD
    rw [hCos] at hV hD
    change t^γ*|p.eval y|≤C ∧ t^γ*|p.derivative.eval y|≤C*N^2/κ
    constructor
    · calc
        _ ≤ t^γ*(I*θ^(-γ)) := mul_le_mul_of_nonneg_left hV (rpow_nonneg ht.le _)
        _ = I*(t^γ*θ^(-γ)) := by ring
        _ ≤ J := mul_le_mul_of_nonneg_left hP hI.le
        _ ≤ _ := hJC₁
    · calc
        _ ≤ t^γ*(I*N*θ^(-γ)/θ) := mul_le_mul_of_nonneg_left hD (rpow_nonneg ht.le _)
        _ = (I*N*(t^γ*θ^(-γ)))/θ := by ring
        _ ≤ (J*N)/θ := by
          apply div_le_div_of_nonneg_right _ hθ₀.le
          refine (mul_le_mul_of_nonneg_left hP (mul_nonneg hI.le hN.le)).trans_eq ?_
          dsimp only [J]
          ring
        _ ≤ (J*N)/(a*t) := div_le_div_of_nonneg_left (mul_nonneg hJ.le hN.le)
          (mul_pos ha ht) hScaleθ
        _ = (J/a)*N^2/κ := by dsimp only [t]; field_simp [ha.ne',hκ.ne',hN.ne']
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hJC₂ (sq_nonneg _)) hκ.le

end
end PersymmetricExtremals.Finite.CosineModel
