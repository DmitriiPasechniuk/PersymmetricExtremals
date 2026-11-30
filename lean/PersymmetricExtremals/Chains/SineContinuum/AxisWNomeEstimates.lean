import PersymmetricExtremals.Chains.SineContinuum.AxisLegendreDerivativeControl

/-! Legendre derivative bounds in the real nome coordinates, for the boundary terms. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set

theorem axisLegendreW_q_derivative_estimates (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ u > 0, u ≤ axisUB →
      |deriv (axisLegendreW n) u| ≤ C*axisEll u^2 ∧
      sinh u*|deriv (deriv (axisLegendreW n)) u| ≤ C*axisEll u^2 := by
  obtain ⟨A,hA,hDeriv⟩ := axisLegendreW_derivative_control n
  let K := 1024*(1+axisUB+1/2)^2
  let M := cosh axisUB
  let S := sinh axisUB
  let N := (n:ℝ)+1/2
  let C₁ := M*K+A*(1+K)
  let C₂ := (M^2+2*N^2*S^2+1/2)*K+4*A^2
  have hC₁ : 0 ≤ C₁ := add_nonneg (mul_nonneg (cosh_pos _).le (by positivity)) (by positivity)
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂,K]; positivity
  refine ⟨C₁+C₂+1,by linarith only [hC₁,hC₂],?_⟩
  intro u hu hb
  let l := axisEll u
  let q := realLegendreQ n (cosh u)
  have hs := sinh_pos_iff.mpr hu
  have hf : axisLegendreW n u = sinh u*q^2 := axisLegendreW_formula n hu
  obtain ⟨hl,hlo,_,ha,_⟩ := axis_q_boundary_geometry hu hb
  have hl₂ : (1:ℝ) ≤ l^2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hl 2
  have hQ : q^2 ≤ K*l^2 := by
    let E := exp (-(l/2))
    have hE : 0 < E := exp_pos _
    have hLo : 8*E ≤ sinh u := hlo.trans ha
    have hW := axisLegendreW_small_nome_bound n hu hb
    rw [hf] at hW
    have hW' : sinh u*q^2 ≤ 8*(K*l^2)*E := by
      dsimp [K,l,E]
      convert hW using 1
      ring
    apply (mul_le_mul_iff_of_pos_left (mul_pos (show 0 < (8:ℝ) by norm_num) hE)).1
    calc
      _ ≤ sinh u*q^2 := mul_le_mul_of_nonneg_right hLo (sq_nonneg q)
      _ ≤ 8*(K*l^2)*E := hW'
      _ = _ := by ring
  have hQ' : 2*q ≤ (1+K)*l^2 := by nlinarith only [sq_nonneg (q-1),hQ,hl₂]
  have hCos : cosh u ≤ M := by
    apply cosh_le_cosh.mpr
    simpa only [abs_of_pos hu,abs_of_pos axisUB_pos] using hb
  have hSinh : sinh u ≤ S := sinh_strictMono.monotone hb
  have hCos₂ := pow_le_pow_left₀ (cosh_pos u).le hCos 2
  have hSinh₂ := pow_le_pow_left₀ hs.le hSinh 2
  have h1 : |deriv (axisLegendreW n) u| ≤ C₁*l^2 := by
    have h := (hDeriv u hu).1
    rw [hf] at h
    change |deriv (axisLegendreW n) u| ≤ cosh u/sinh u*(sinh u*q^2)+2*A*q at h
    have he : cosh u/sinh u*(sinh u*q^2) = cosh u*q^2 := by field_simp [hs.ne']
    rw [he] at h
    have hM := mul_le_mul_of_nonneg hCos hQ (cosh_pos u).le (by positivity)
    have hA' := mul_le_mul_of_nonneg_left hQ' hA.le
    dsimp [C₁]
    nlinarith only [h,hM,hA']
  have h2 : sinh u*|deriv (deriv (axisLegendreW n)) u| ≤ C₂*l^2 := by
    have h := mul_le_mul_of_nonneg_left (hDeriv u hu).2 hs.le
    rw [hf] at h
    have he : sinh u*(((cosh u/sinh u)^2+2*N^2+1/(2*sinh u^2))*(sinh u*q^2)+4*A^2/sinh u) =
        (cosh u^2+2*N^2*sinh u^2+1/2)*q^2+4*A^2 := by field_simp [hs.ne']
    rw [he] at h
    have hm : cosh u^2+2*N^2*sinh u^2+1/2 ≤ M^2+2*N^2*S^2+1/2 := by
      nlinarith only [hCos₂,mul_le_mul_of_nonneg_left hSinh₂ (show 0 ≤ 2*N^2 by positivity)]
    have hMul := mul_le_mul_of_nonneg hm hQ (by positivity) (by positivity)
    dsimp [C₂]
    nlinarith only [h,hMul,mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ 4*A^2 by positivity)]
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₂]) (sq_nonneg l)),
    h2.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₁]) (sq_nonneg l))⟩

theorem axisLegendreW_rho_derivative_estimates (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ u > 0, axisUB ≤ u →
      |deriv (axisLegendreW n) u| ≤ C*exp (-axisTailT u) ∧
      |deriv (deriv (axisLegendreW n)) u| ≤ C*exp (-axisTailT u) := by
  obtain ⟨A,hA,hDeriv⟩ := axisLegendreW_derivative_control n
  let N := (n:ℝ)+1/2
  let C₁ := (257+A)*(128*π)+256*A
  let C₂ := ((257:ℝ)^2+2*N^2+256^2/2)*(128*π)+1024*A^2
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁+C₂+1,by linarith only [hC₁,hC₂],?_⟩
  intro u hu hb
  let E := exp (-axisTailT u)
  let q := realLegendreQ n (cosh u)
  let v := sqrt (sinh u)
  have hs := sinh_pos_iff.mpr hu
  have hv : 0 < v := sqrt_pos.mpr hs
  have hv₂ : v^2 = sinh u := sq_sqrt hs.le
  have hE₀ : 0 < E := exp_pos _
  obtain ⟨ht,_,_,_,hInv⟩ := axis_rho_boundary_geometry hu hb
  have hE : E ≤ 1 := exp_le_one_iff.mpr (by linarith only [ht])
  have hW := axisLegendreW_large_nome_bound n hu hb
  have hW₀ : 0 ≤ axisLegendreW n u := sq_nonneg _
  have hInvU : (sinh u)⁻¹ ≤ 256 := by
    apply hInv.trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (show (0:ℝ) ≤ 256 by norm_num)
  have hQ : 2*q ≤ axisLegendreW n u+(sinh u)⁻¹ := by
    have he : axisLegendreW n u+(sinh u)⁻¹-2*q = (v*q-v⁻¹)^2 := by
      rw [axisLegendreW_formula n hu,← hv₂]
      change v^2*q^2+(v^2)⁻¹-2*q = _
      field_simp [hv.ne']
      ring
    have h := he.symm ▸ sq_nonneg (v*q-v⁻¹)
    linarith only [h]
  have hCoth : cosh u/sinh u ≤ 257 := by
    have he : cosh u/sinh u = 1+exp (-u)*(sinh u)⁻¹ := by
      rw [← cosh_sub_sinh]
      field_simp [hs.ne']
      ring
    have h := mul_le_of_le_one_left ((inv_pos.mpr hs).le)
      (exp_le_one_iff.mpr (neg_nonpos.mpr hu.le))
    linarith only [he,h,hInvU]
  have hCoth₀ : 0 ≤ cosh u/sinh u := div_nonneg (cosh_pos _).le hs.le
  have hB : 1/(2*sinh u^2) ≤ 256^2/2 := by
    have he : 1/(2*sinh u^2) = ((sinh u)⁻¹)^2/2 := by field_simp [hs.ne']
    rw [he]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (inv_pos.mpr hs).le hInvU 2) two_pos.le
  have h1 : |deriv (axisLegendreW n) u| ≤ C₁*E := by
    have hf := (hDeriv u hu).1
    have h1 := mul_le_mul_of_nonneg hCoth hW hCoth₀ (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hQ.trans (add_le_add hW hInv)) hA.le
    change |deriv (axisLegendreW n) u| ≤ cosh u/sinh u*axisLegendreW n u+2*A*q at hf
    dsimp [C₁,E]
    nlinarith only [hf,h1,h2]
  have h2 : |deriv (deriv (axisLegendreW n)) u| ≤ C₂*E := by
    have h := (hDeriv u hu).2
    change |deriv (deriv (axisLegendreW n)) u| ≤
      ((cosh u/sinh u)^2+2*N^2+1/(2*sinh u^2))*axisLegendreW n u+4*A^2/sinh u at h
    have hSq := pow_le_pow_left₀ hCoth₀ hCoth 2
    have hCoef : (cosh u/sinh u)^2+2*N^2+1/(2*sinh u^2) ≤ (257:ℝ)^2+2*N^2+256^2/2 := by
      linarith only [hSq,hB]
    have h1 := mul_le_mul_of_nonneg' hCoef hW hW₀ (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hInv (show 0 ≤ 4*A^2 by positivity)
    have he : 4*A^2/sinh u = (4*A^2)*(sinh u)⁻¹ := by rw [div_eq_mul_inv]
    rw [he] at h
    dsimp [C₂,E]
    nlinarith only [h,h1,h2]
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₂]) hE₀.le),
    h2.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₁]) hE₀.le)⟩

end

end PersymmetricExtremals.Chains.SineContinuum
