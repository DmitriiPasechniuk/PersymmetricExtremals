import PersymmetricExtremals.Finite.CosineEnvelopeDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set Polynomial
noncomputable section

private theorem sine_sector_lower {θ : ℝ} (hθ : θ∈Icc (0:ℝ) (3*π/4)) :
    (2/(3*π))*θ≤sin θ := by
  by_cases h : θ≤π/2
  · have hC : 2/(3*π)≤2/π := div_le_div_of_nonneg_left (by norm_num) pi_pos
      (by linarith only [pi_pos])
    exact (mul_le_mul_of_nonneg_right hC hθ.1).trans (mul_le_sin hθ.1 h)
  · have hSh : θ/3≤π-θ := by linarith only [hθ.2]
    have h₀ : 0≤π-θ := by linarith only [pi_pos,hθ.2]
    have h₁ : π-θ≤π/2 := by linarith only [lt_of_not_ge h]
    calc
      _ = (2/π)*(θ/3) := by ring
      _ ≤ (2/π)*(π-θ) := mul_le_mul_of_nonneg_left hSh (by positivity)
      _ ≤ _ := by simpa only [sin_pi_sub] using mul_le_sin h₀ h₁

private theorem cosine_sector_gap {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤3*π/4) :
    ((2/(3*π))^2/2)*(a+b)*(b-a)≤cos a-cos b := by
  let q := 2/(3*π)
  have hq : 0<q := by dsimp only [q]; positivity
  have hSum : (a+b)/2∈Icc (0:ℝ) (3*π/4) :=
    ⟨by linarith only [ha,hab],by linarith only [hab,hb]⟩
  have hDiff : (b-a)/2∈Icc (0:ℝ) (3*π/4) :=
    ⟨by linarith only [hab],by linarith only [ha,hb,pi_pos]⟩
  have hSum' := sine_sector_lower hSum
  have hDiff' := sine_sector_lower hDiff
  rw [cos_sub_cos,show (a-b)/2= -((b-a)/2) by ring,sin_neg]
  calc
    _ = 2*((q*((a+b)/2))*(q*((b-a)/2))) := by dsimp only [q]; ring
    _ ≤ 2*(sin ((a+b)/2)*sin ((b-a)/2)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hSum' hDiff' (mul_nonneg hq.le hDiff.1)
        ((mul_nonneg hq.le hSum.1).trans hSum')) (by norm_num)
    _ = _ := by ring

/-- Relative angular control from the quadratic distance to a model node in the interior. -/
theorem cosine_interior_angle_of_near {φ y : ℝ} (hφ : 0<φ) (hφMax : φ≤2*π/3)
    (hy : |y-cos φ|≤((2/(3*π))^2/16)*φ^2) :
    ∃ θ∈Icc (0:ℝ) (3*π/4), cos θ=y ∧ φ/2≤θ ∧ θ≤9*φ/8 := by
  let q := 2/(3*π)
  have hQ : 0≤q^2*φ^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hα : 0≤φ/2 := by positivity
  have hβ : 9*φ/8≤3*π/4 := by linarith only [hφMax]
  have hL := cosine_sector_gap (a := φ/2) (b := φ) hα (by linarith only [hφ])
    (by linarith only [hφMax,pi_pos])
  have hR := cosine_sector_gap (a := φ) (b := 9*φ/8) hφ.le (by linarith only [hφ]) hβ
  change |y-cos φ|≤(q^2/16)*φ^2 at hy
  change (q^2/2)*(φ/2+φ)*(φ-φ/2)≤_ at hL
  change (q^2/2)*(φ+9*φ/8)*(9*φ/8-φ)≤_ at hR
  have hY₁ : cos (9*φ/8)≤y := by nlinarith only [hR,hQ,(abs_le.mp hy).1]
  have hY₂ : y≤cos (φ/2) := by nlinarith only [hL,hQ,(abs_le.mp hy).2]
  have hY₀ : -1≤y := (neg_one_le_cos _).trans hY₁
  have hY₃ : y≤1 := hY₂.trans (cos_le_one _)
  let θ := arccos y
  have hLθ : φ/2≤θ := by
    rw [← arccos_cos hα (by linarith only [hφMax,pi_pos])]
    exact arccos_le_arccos hY₂
  have hRθ : θ≤9*φ/8 := by
    rw [← arccos_cos (by positivity : 0≤9*φ/8) (by linarith only [hβ,pi_pos])]
    exact arccos_le_arccos hY₁
  exact ⟨θ,⟨hα.trans hLθ,hRθ.trans hβ⟩,cos_arccos hY₀ hY₃,hLθ,hRθ⟩

/-- The angular envelope gives a bound for the spectral derivative away from the endpoints. -/
theorem cosine_model_interior_polynomial {γ d : ℝ} (hγ : 0<γ) (hd : 0<d) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ m : Fin (n+1), (m.val:ℝ)≤((n:ℝ)+1)/2+1 →
      ∀ θ∈Icc (0:ℝ) (3*π/4), 0<θ →
      let p := modelPolynomial n γ d hγ hd m
      |p.eval (cos θ)|≤C*θ^(-γ) ∧
        |p.derivative.eval (cos θ)|≤C*((n:ℝ)+1)*θ^(-γ)/θ := by
  obtain ⟨A,hA,hEnv⟩ := cosine_model_envelope hγ hd
  obtain ⟨D,hD,hAng⟩ := cosine_model_envelope_derivative hγ hd
  let q := 2/(3*π)
  let C := max A (D/q)
  have hq : 0<q := by dsimp only [q]; positivity
  have hAC : A≤C := le_max_left _ _
  have hDC : D/q≤C := le_max_right _ _
  refine ⟨C,hA.trans_le hAC,?_⟩
  intro n m hm θ hθ hθ₀
  let N := (n:ℝ)+1
  let p := modelPolynomial n γ d hγ hd m
  have hN : 0<N := by dsimp only [N]; positivity
  have hM : m.val≤n := Nat.le_of_lt_succ m.isLt
  have hStrip : (θ:ℂ)∈cosineEnvelopeStrip n := by
    change |(θ:ℂ).re|≤3*π/4+2/N ∧ |(θ:ℂ).im|≤2/N
    rw [Complex.ofReal_re,Complex.ofReal_im,abs_zero,abs_of_nonneg hθ.1]
    exact ⟨hθ.2.trans (le_add_of_nonneg_right (by positivity)),by positivity⟩
  have hθC : (θ:ℂ)≠0 := by exact_mod_cast hθ₀.ne'
  have hValue := (hEnv n m.val hM hm (θ:ℂ) hStrip).2 hθC
  rw [← Complex.ofReal_cos,complexModelValue_eq_polynomial hγ hd m,
    show ((cos θ:ℝ):ℂ)=(algebraMap ℝ ℂ) (cos θ) from rfl,Polynomial.eval₂_hom,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hθ.1] at hValue
  change ‖((p.eval (cos θ):ℝ):ℂ)‖≤A*θ^(-γ) at hValue
  rw [Complex.norm_real,Real.norm_eq_abs] at hValue
  refine ⟨hValue.trans (mul_le_mul_of_nonneg_right hAC (rpow_nonneg hθ.1 _)),?_⟩
  have hChain : deriv (fun t : ℝ => p.eval (cos t)) θ=p.derivative.eval (cos θ)*(-sin θ) :=
    ((p.hasDerivAt (cos θ)).comp θ (Real.hasDerivAt_cos θ)).deriv
  have hBound := hAng n m hm θ hθ
  change |deriv (fun t : ℝ => p.eval (cos t)) θ|≤D*N*(θ+1/N)^(-γ) at hBound
  rw [hChain,abs_mul,abs_neg,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1
    (by linarith only [pi_pos,hθ.2]))] at hBound
  have hSin : q*θ≤sin θ := sine_sector_lower hθ
  have hPow : (θ+1/N)^(-γ)≤θ^(-γ) := by
    rw [rpow_neg (by positivity : 0≤θ+1/N),rpow_neg hθ.1]
    exact inv_anti₀ (rpow_pos_of_pos hθ₀ _) (rpow_le_rpow hθ.1 (le_add_of_nonneg_right (by positivity)) hγ.le)
  have hCoeff : D≤C*q := (div_le_iff₀ hq).mp hDC
  apply (le_div_iff₀ hθ₀).mpr
  have hStep : |p.derivative.eval (cos θ)| *(q*θ)≤D*N*θ^(-γ) :=
    (mul_le_mul_of_nonneg_left hSin (abs_nonneg _)).trans
      (hBound.trans (mul_le_mul_of_nonneg_left hPow (mul_nonneg hD.le hN.le)))
  apply le_of_mul_le_mul_left _ hq
  calc
    q*(|p.derivative.eval (cos θ)| *θ) = |p.derivative.eval (cos θ)| *(q*θ) := by ring
    _ ≤ D*N*θ^(-γ) := hStep
    _ ≤ (C*q)*N*θ^(-γ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCoeff hN.le) (rpow_nonneg hθ.1 _)
    _ = _ := by ring

end
end PersymmetricExtremals.Finite.CosineModel
