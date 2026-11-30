import PersymmetricExtremals.Finite.CosineModelEnvelope
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set Metric Polynomial
noncomputable section

/-- Cauchy's estimate for the derivative with respect to the printed real angle. -/
theorem cosine_model_envelope_derivative {γ d : ℝ} (hγ : 0<γ) (hd : 0<d) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ m : Fin (n+1), (m.val:ℝ)≤((n:ℝ)+1)/2+1 →
      ∀ θ₀∈Icc (0:ℝ) (3*π/4),
      let f (θ : ℝ) := (modelPolynomial n γ d hγ hd m).eval (cos θ)
      |deriv f θ₀|≤C*((n:ℝ)+1)*(θ₀+1/((n:ℝ)+1))^(-γ) := by
  obtain ⟨K,hK,hEnvelope⟩ := cosine_model_envelope hγ hd
  let C := K*(3:ℝ)^γ
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro n m hm θ₀ hθ₀
  dsimp only
  let N := (n:ℝ)+1
  let M := (m.val:ℝ)+1
  let ρ := 1/N
  let c : ℂ := θ₀
  let q := θ₀+ρ
  let F (θ : ℂ) := complexModelValue n hγ hd m (Complex.cos θ)
  let f (θ : ℝ) := (modelPolynomial n γ d hγ hd m).eval (cos θ)
  let P := (normalizedLeading (model n γ d hγ hd) m).map (algebraMap ℝ ℂ)
  have hN : 0<N := by dsimp only [N]; positivity
  have hρ : 0<ρ := div_pos zero_lt_one hN
  have hq : 0<q := add_pos_of_nonneg_of_pos hθ₀.1 hρ
  have hM : 0<M := by dsimp only [M]; positivity
  have hmN : m.val≤n := Nat.le_of_lt_succ m.isLt
  have hMN : M≤N := by dsimp only [M,N]; exact_mod_cast Nat.succ_le_succ hmN
  have hNρ : N*ρ=1 := by dsimp only [ρ]; field_simp [hN.ne']
  have hFθ (θ : ℂ) : F θ=P.eval (Complex.cos θ) := by
    dsimp only [F,P,complexModelValue]
    rw [Polynomial.eval_map]
  have hDiff : Differentiable ℂ F := by
    intro θ
    rw [show F=(fun z : ℂ => P.eval (Complex.cos z)) from funext hFθ]
    exact ((P.hasDerivAt (Complex.cos θ)).comp θ (Complex.hasDerivAt_cos θ)).differentiableAt
  have hCircle (θ : ℂ) (hθ : θ∈sphere c ρ) : ‖F θ‖≤C*q^(-γ) := by
    have hdist : ‖θ-c‖=ρ := by simpa only [mem_sphere,dist_eq_norm] using hθ
    have hRe : |θ.re-θ₀|≤ρ := by
      have H := Complex.abs_re_le_norm (θ-c)
      change |(θ-c).re|≤‖θ-c‖ at H
      rw [Complex.sub_re,show c.re=θ₀ from Complex.ofReal_re θ₀,hdist] at H
      exact H
    have hIm : |θ.im|≤ρ := by
      have H := Complex.abs_im_le_norm (θ-c)
      rw [Complex.sub_im,show c.im=0 from Complex.ofReal_im θ₀,sub_zero,hdist] at H
      exact H
    have hθStrip : θ∈cosineEnvelopeStrip n := by
      change |θ.re|≤3*π/4+2/N ∧ |θ.im|≤2/N
      have hρ₂ : ρ≤2/N := div_le_div_of_nonneg_right (by norm_num) hN.le
      refine ⟨?_,hIm.trans hρ₂⟩
      calc
        _ = |θ.re-θ₀+θ₀| := by rw [sub_add_cancel]
        _ ≤ |θ.re-θ₀|+|θ₀| := abs_add_le _ _
        _ ≤ ρ+θ₀ := by rw [abs_of_nonneg hθ₀.1]; exact add_le_add hRe le_rfl
        _ ≤ _ := by linarith only [hρ₂,hθ₀.2]
    obtain ⟨hl,hu⟩ := hEnvelope n m.val hmN hm θ hθStrip
    by_cases hc : θ₀≤2*ρ
    · have hClose : M*q≤3 := by
        have hq₀ : q≤3*ρ := by dsimp only [q]; linarith only [hc]
        calc
          _ ≤ N*(3*ρ) := mul_le_mul hMN hq₀ hq.le hN.le
          _ = 3*(N*ρ) := by ring
          _ = _ := by rw [hNρ,mul_one]
      have hPow : M^γ≤(3:ℝ)^γ*q^(-γ) := by
        rw [rpow_neg hq.le,← div_eq_mul_inv]
        apply (le_div_iff₀ (rpow_pos_of_pos hq _)).mpr
        rw [← mul_rpow hM.le hq.le]
        exact rpow_le_rpow (by positivity) hClose hγ.le
      exact hl.trans ((mul_le_mul_of_nonneg_left hPow hK.le).trans_eq (by dsimp only [C]; ring))
    · have hFar : q/3≤‖θ‖ := by
        calc
          _ ≤ θ₀-ρ := by dsimp only [q]; linarith only [lt_of_not_ge hc]
          _ ≤ θ.re := by linarith only [(abs_le.mp hRe).1]
          _ ≤ _ := Complex.re_le_norm _
      have hNorm : 0<‖θ‖ := (div_pos hq (by norm_num)).trans_le hFar
      have hz : θ≠0 := norm_pos_iff.mp hNorm
      have hPow : ‖θ‖^(-γ)≤(3:ℝ)^γ*q^(-γ) := by
        rw [rpow_neg hNorm.le,rpow_neg hq.le,← div_eq_mul_inv,← one_div]
        apply (div_le_div_iff₀ (rpow_pos_of_pos hNorm _) (rpow_pos_of_pos hq _)).mpr
        rw [one_mul,← mul_rpow (by norm_num : (0:ℝ)≤3) hNorm.le]
        have H : q≤3*‖θ‖ := by linarith only [hFar]
        exact rpow_le_rpow hq.le H hγ.le
      exact (hu hz).trans ((mul_le_mul_of_nonneg_left hPow hK.le).trans_eq (by dsimp only [C]; ring))
  have hComplex : ‖deriv F c‖≤C*q^(-γ)/ρ :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hDiff.diffContOnCl hCircle
  have hReal (t : ℝ) : (F (t:ℂ)).re=f t := by
    dsimp only [F,f]
    rw [← Complex.ofReal_cos,complexModelValue_eq_polynomial hγ hd m]
    change ((modelPolynomial n γ d hγ hd m).eval₂ (algebraMap ℝ ℂ)
      ((algebraMap ℝ ℂ) (cos t))).re=_
    rw [Polynomial.eval₂_hom]
    rfl
  have hEq : (fun t : ℝ => (F (t:ℂ)).re)=f := funext hReal
  have hCD : HasDerivAt F (deriv F c) (θ₀:ℂ) := (hDiff c).hasDerivAt
  have hD : HasDerivAt (fun t : ℝ => (F (t:ℂ)).re) (deriv F c).re θ₀ := hCD.real_of_complex
  rw [hEq] at hD
  change |deriv f θ₀|≤C*N*q^(-γ)
  rw [hD.deriv]
  calc
    _ ≤ ‖deriv F c‖ := Complex.abs_re_le_norm _
    _ ≤ C*q^(-γ)/ρ := hComplex
    _ = _ := by dsimp only [ρ]; field_simp [hN.ne']

end
end PersymmetricExtremals.Finite.CosineModel
