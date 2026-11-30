import PersymmetricExtremals.Finite.CosineCouplingBounds
import PersymmetricExtremals.Finite.CosineDiagonalBounds

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
noncomputable section

variable {γ d : ℝ}

/-- The estimates in the proof of Lemma A.7, before its finite-size patch. -/
theorem cosine_coefficient_expansion_support (hγ : 0<γ) (hd : 0<d) :
    ∃ K > (0:ℝ), ∃ n₀ : ℕ, ∀ n≥n₀, ∀ j : Fin n,
      1≤j.val → (j.val:ℝ)≤((n:ℝ)+1)/2+2 →
      let m := (j.val:ℝ)
      let h := step n γ d
      let v := center γ d
      let x := cosineCoefficientCorrection n γ d j.val
      let y := cosineCoefficientCorrection n γ d (j.val+1)
      let J := model n γ d hγ hd
      (∀ s ∈ Icc (0:ℝ) (γ+d+1), (m+v)*h/K≤(m+s)*h ∧ (m+s)*h≤2*π/3) ∧
      |log (B n γ d j.val)-x|≤K/m^2 ∧ |log (C n γ d j.val)+x|≤K/m^2 ∧
      |x|≤K/m ∧ |x-y|≤K/m^2 ∧ |cosh x-1|≤K/m^2 ∧
      |J.matrix j.castSucc j.succ-1/2|≤K/m^2 ∧ |J.matrix j.castSucc j.castSucc|≤K/m^2 := by
  obtain ⟨n₀,hSector⟩ := coefficient_angle_sector hγ hd
  obtain ⟨A,hA,n₁,hLog⟩ := cosine_coefficients_log_linear hγ hd
  obtain ⟨D,hD,n₂,hX⟩ := cosine_coefficient_correction_bounds hγ hd
  obtain ⟨_,B,_,hB,n₃,hLink⟩ := cosine_bulk_coupling_bounds hγ hd
  obtain ⟨C₀,hC₀,n₄,hDiag⟩ := cosine_bulk_diagonal_bounds hγ hd
  let v := center γ d
  let S := 2*(1+v)
  let E := exp D*D^2
  let K := S+A+D+E+B+C₀
  have hv : 0<v := by dsimp only [v,center]; positivity
  have hS : 0<S := by dsimp only [S]; positivity
  have hE : 0<E := by dsimp only [E]; positivity
  have hZ : 0<K := by dsimp only [K]; positivity
  refine ⟨K,hZ,max (max n₀ n₁) (max n₂ (max n₃ n₄)),?_⟩
  intro n hn j hj hJ
  dsimp only
  let m := (j.val:ℝ)
  let h := step n γ d
  let x := cosineCoefficientCorrection n γ d j.val
  have hm : 1≤m := by dsimp only [m]; exact_mod_cast hj
  have hh : 0<h := step_pos hγ hd
  have hn₀ : n₀≤n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn₁ : n₁≤n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hr : max n₂ (max n₃ n₄)≤n := (le_max_right _ _).trans hn
  have hn₂ : n₂≤n := (le_max_left _ _).trans hr
  have hn₃ : n₃≤n := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hn₄ : n₄≤n := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  obtain ⟨hLogB,hLogC⟩ := hLog n hn₁ j.val hj (hJ.trans (by linarith))
  obtain ⟨hx,hDiff⟩ := hX n hn₂ j.val hj hJ
  have hkS : S≤K := by dsimp only [K]; linarith only [hA,hD,hE,hB,hC₀]
  have hkA : A≤K := by dsimp only [K]; linarith only [hS,hD,hE,hB,hC₀]
  have hkD : D≤K := by dsimp only [K]; linarith only [hS,hA,hE,hB,hC₀]
  have hkE : E≤K := by dsimp only [K]; linarith only [hS,hA,hD,hB,hC₀]
  have hkB : B≤K := by dsimp only [K]; linarith only [hS,hA,hD,hE,hC₀]
  have hkC : C₀≤K := by dsimp only [K]; linarith only [hS,hA,hD,hE,hB]
  have hAngles : ∀ s ∈ Icc (0:ℝ) (γ+d+1), (m+v)*h/K≤(m+s)*h ∧ (m+s)*h≤2*π/3 := by
    intro s hs
    have hs' : s∈Icc (-1/2:ℝ) (γ+d+1) := ⟨(by norm_num : (-1/2:ℝ)≤0).trans hs.1,hs.2⟩
    obtain ⟨hl,hu⟩ := hSector n hn₀ j.val hj (hJ.trans (by linarith)) s hs'
    refine ⟨?_,hu⟩
    calc
      _ ≤ (m+v)*h/S := div_le_div_of_nonneg_left (by positivity) hS hkS
      _ ≤ (m/2)*h := by
        apply (div_le_iff₀ hS).mpr
        have hb : m+v≤m*(1+v) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hm) hv.le]
        calc
          _ ≤ (m*(1+v))*h := mul_le_mul_of_nonneg_right hb hh.le
          _ = _ := by dsimp only [S]; ring
      _ ≤ _ := hl
  have hHyper : |cosh x-1|≤E/m^2 := by
    have h₀ : |x|≤D := hx.trans (div_le_self hD.le hm)
    have hx₂ : x^2≤(D/m)^2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    calc
      _ ≤ exp D*x^2 := cosh_quadratic_remainder h₀
      _ ≤ exp D*(D/m)^2 := mul_le_mul_of_nonneg_left hx₂ (exp_pos _).le
      _ = _ := by dsimp only [E]; rw [div_pow,mul_div_assoc]
  have hEntry := (hLink n hn₃ j hj hJ).2
  have hDiag' := hDiag n hn₄ j.castSucc hj j.isLt hJ
  exact ⟨hAngles,hLogB.trans (div_le_div_of_nonneg_right hkA (sq_nonneg _)),
    hLogC.trans (div_le_div_of_nonneg_right hkA (sq_nonneg _)),
    hx.trans (div_le_div_of_nonneg_right hkD (by positivity)),
    hDiff.trans (div_le_div_of_nonneg_right hkD (sq_nonneg _)),
    hHyper.trans (div_le_div_of_nonneg_right hkE (sq_nonneg _)),
    hEntry.trans (div_le_div_of_nonneg_right hkB (sq_nonneg _)),
    hDiag'.trans (div_le_div_of_nonneg_right hkC (sq_nonneg _))⟩

end
end PersymmetricExtremals.Finite.CosineModel
