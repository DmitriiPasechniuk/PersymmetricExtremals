import PersymmetricExtremals.Chains.SineContinuum.AxisRNomeEstimates
import PersymmetricExtremals.Chains.SineContinuum.AxisWNomeEstimates
import PersymmetricExtremals.Chains.SineContinuum.AxisKernelXiNomeBounds

/-! Endpoint majorants for the real Appell pairing. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set

private theorem abs_mul_le_bounds {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg ha hb (abs_nonneg _) ((abs_nonneg _).trans hb)

private theorem abs_xiZero_weight {u a X B : ℝ} (ha : 0 ≤ a) (hX : |a*axisXi u| ≤ X)
    (hR : |a*deriv axisR u| ≤ B) : |a*axisXiZero u| ≤ X+2*B := by
  have hm : |max (deriv axisR u) 0| ≤ |deriv axisR u| := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have he : a*axisXiZero u = a*axisXi u-(2*a)*max (deriv axisR u) 0 := by
    rw [axisXi_eq_zero_add]
    ring
  have hr : |(2*a)*max (deriv axisR u) 0| ≤ 2*B := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg two_pos.le ha)]
    rw [abs_mul,abs_of_nonneg ha] at hR
    have h := (mul_le_mul_of_nonneg_left hm ha).trans hR
    nlinarith only [h]
  rw [he,sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add hX (by simpa only [abs_neg] using hr))

private theorem abs_appell_boundary_le (n : ℕ) {u : ℝ} (hu : 0 < u) :
    |axisAppellBoundary axisR (axisLegendreW n) u| ≤
      |axisR u*deriv (deriv (axisLegendreW n)) u|+
      |deriv axisR u*deriv (axisLegendreW n) u|+
      |deriv (deriv axisR) u*axisLegendreW n u|+
      |axisR u*axisLegendreW n u/sinh u^2| := by
  have h : -(4*(axisPotential u*axisR u*axisLegendreW n u)) =
      axisR u*axisLegendreW n u/sinh u^2 := by
    unfold axisPotential
    field_simp [(sinh_pos_iff.mpr hu).ne']
  unfold axisAppellBoundary
  rw [sub_eq_add_neg _ (4*(axisPotential u*axisR u*axisLegendreW n u)),h,sub_eq_add_neg]
  calc
    _ ≤ |axisR u*deriv (deriv (axisLegendreW n)) u+-(deriv axisR u*deriv (axisLegendreW n) u)+
        deriv (deriv axisR) u*axisLegendreW n u|+|axisR u*axisLegendreW n u/sinh u^2| := abs_add_le _ _
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      apply (abs_add_le _ _).trans
      apply add_le_add ?_ le_rfl
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])

theorem axisLegendrePairing_q_majorant (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ u > 0, u ≤ axisUB →
      let K := C*axisEll u^4*exp (-(axisEll u/2))
      |axisR u*axisLegendreW n u| ≤ K ∧
      |axisAppellBoundary axisR (axisLegendreW n) u| ≤ K ∧
      |axisAOne u*(axisR u*deriv (axisLegendreW n) u)| ≤ K ∧
      |axisAOne u*(deriv axisR u*axisLegendreW n u)| ≤ K ∧
      |axisAOne u*(axisXiZero u*axisLegendreW n u)| ≤ K := by
  obtain ⟨B,hB,hW'⟩ := axisLegendreW_q_derivative_estimates n
  let M := 8192*(1+axisUB+1/2)^2
  let C := (128:ℝ)^2*M+(4352*B+4001*M)+(128:ℝ)^3*B+33*128^2*M+(120+66*128^2)*M+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u hu hb
  let a := axisAOne u
  let l := axisEll u
  let E := exp (-(l/2))
  let L := l^4*E
  let W := axisLegendreW n u
  let W₁ := deriv (axisLegendreW n) u
  let W₂ := deriv (deriv (axisLegendreW n)) u
  have ha : 0 < a := (axisA_pos hu).1
  have hs := sinh_pos_iff.mpr hu
  obtain ⟨hl,_,hea,hes,_⟩ := axis_q_boundary_geometry hu hb
  have hAE : a ≤ 128*E := hea
  have hAS : a ≤ sinh u := hes
  obtain ⟨hr,hr₁,hr₂⟩ := axisR_q_boundary_estimates hu hb
  have hR : |axisR u| ≤ a^2*l^2 := hr
  have hR₁ : |deriv axisR u| ≤ 33*a*l^2 := hr₁
  have hR₂ : |deriv (deriv axisR) u| ≤ 4000*l^2 := hr₂
  obtain ⟨hw₁,hw₂⟩ := hW' u hu hb
  have hW₁ : |W₁| ≤ B*l^2 := hw₁
  have hW₂ : sinh u*|W₂| ≤ B*l^2 := hw₂
  have hW₀ : 0 ≤ W := sq_nonneg _
  have hW : |W| ≤ M*l^2*E := (abs_of_nonneg hW₀).trans_le (axisLegendreW_small_nome_bound n hu hb)
  have hE : E ≤ 1 := exp_le_one_iff.mpr (by linarith only [hl])
  have hA : a ≤ 128 := by
    apply hAE.trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (show (0:ℝ) ≤ 128 by norm_num)
  have hA₂ := pow_le_pow_left₀ ha.le hA 2
  have hA₃ : a^2*a ≤ (128:ℝ)^3*E := by
    have h := mul_le_mul_of_nonneg hA₂ hAE (sq_nonneg a) (by positivity)
    nlinarith only [h]
  have hL : 0 ≤ L := by dsimp [L,E]; positivity
  have hI₁ : |a*(axisR u*W₁)| ≤ (128:ℝ)^3*B*L := by
    have h := abs_mul_le_bounds (show |a| ≤ a by rw [abs_of_pos ha]) (abs_mul_le_bounds hR hW₁)
    have h' := mul_le_mul_of_nonneg_right hA₃ (show 0 ≤ B*l^4 by positivity)
    dsimp [L]
    nlinarith only [h,h']
  have hI₂ : |a*(deriv axisR u*W)| ≤ 33*128^2*M*L := by
    have h := abs_mul_le_bounds (show |a| ≤ a by rw [abs_of_pos ha]) (abs_mul_le_bounds hR₁ hW)
    have h' := mul_le_mul_of_nonneg_right hA₂ (show 0 ≤ 33*M*l^4*E by positivity)
    dsimp [L]
    nlinarith only [h,h']
  have hI₃ : |a*(axisXiZero u*W)| ≤ (120+66*128^2)*M*L := by
    have hB' : |a*deriv axisR u| ≤ 33*128^2*l^2 := by
      have h := abs_mul_le_bounds (show |a| ≤ a by rw [abs_of_pos ha]) hR₁
      have h' := mul_le_mul_of_nonneg_right hA₂ (show 0 ≤ 33*l^2 by positivity)
      nlinarith only [h,h']
    have hXi : |a*axisXi u| ≤ 120*l^2 := axisXi_small_nome_bound hu hb
    have h := abs_mul_le_bounds (abs_xiZero_weight ha.le hXi hB') hW
    rw [← mul_assoc]
    dsimp [L]
    nlinarith only [h]
  have hRW : |axisR u*W| ≤ 128^2*M*L := by
    have h := abs_mul_le_bounds hR hW
    have h' := mul_le_mul_of_nonneg_right hA₂ (show 0 ≤ M*l^4*E by positivity)
    dsimp [L]
    nlinarith only [h,h']
  have hT₁ : |axisR u*W₂| ≤ 128*B*L := by
    have h := abs_mul_le_bounds hR (le_refl |W₂|)
    have h' := mul_le_mul_of_nonneg_right hAS (abs_nonneg W₂)
    have h'' := mul_le_mul_of_nonneg_left (h'.trans hW₂) (show 0 ≤ a*l^2 by positivity)
    have h''' := mul_le_mul_of_nonneg_right hAE (show 0 ≤ B*l^4 by positivity)
    dsimp [L]
    nlinarith only [h,h'',h''']
  have hT₂ : |deriv axisR u*W₁| ≤ 4224*B*L := by
    have h := abs_mul_le_bounds hR₁ hW₁
    have h' := mul_le_mul_of_nonneg_right hAE (show 0 ≤ 33*B*l^4 by positivity)
    dsimp [L]
    nlinarith only [h,h']
  have hT₃ : |deriv (deriv axisR) u*W| ≤ 4000*M*L := by
    have h := abs_mul_le_bounds hR₂ hW
    dsimp [L]
    nlinarith only [h]
  have hT₄ : |axisR u*W/sinh u^2| ≤ M*L := by
    have h := abs_mul_le_bounds hR hW
    rw [abs_div,abs_of_nonneg (sq_nonneg (sinh u))]
    apply (div_le_iff₀ (pow_pos hs 2)).2
    have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hAS 2)
      (show 0 ≤ M*L by positivity)
    dsimp [L] at h' ⊢
    nlinarith only [h,h']
  have hAB : |axisAppellBoundary axisR (axisLegendreW n) u| ≤ (4352*B+4001*M)*L :=
    (abs_appell_boundary_le n hu).trans (by nlinarith only [hT₁,hT₂,hT₃,hT₄])
  have lift_bound {x A : ℝ} (h : x ≤ A*L) (hAC : A ≤ C) : x ≤ C*l^4*E := by
    have h' := h.trans (mul_le_mul_of_nonneg_right hAC hL)
    dsimp [L] at h'
    nlinarith only [h']
  exact ⟨lift_bound hRW (by dsimp [C]; linarith only [hM,hB]),
    lift_bound hAB (by dsimp [C]; linarith only [hM,hB]),
    lift_bound hI₁ (by dsimp [C]; linarith only [hM,hB]),
    lift_bound hI₂ (by dsimp [C]; linarith only [hM,hB]),
    lift_bound hI₃ (by dsimp [C]; linarith only [hM,hB])⟩

theorem axisLegendrePairing_rho_majorant (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ u > 0, axisUB ≤ u →
      let K := C*axisTailT u^4*exp (-axisTailT u)
      |axisR u*axisLegendreW n u| ≤ K ∧
      |axisAppellBoundary axisR (axisLegendreW n) u| ≤ K ∧
      |axisATwo u*(axisR u*deriv (axisLegendreW n) u)| ≤ K ∧
      |axisATwo u*(deriv axisR u*axisLegendreW n u)| ≤ K ∧
      |axisATwo u*(axisXiZero u*axisLegendreW n u)| ≤ K := by
  obtain ⟨B,hB,hW'⟩ := axisLegendreW_rho_derivative_estimates n
  let M := 128*π
  let C := 131132*M+10*B+2*M+4*B+16*M+532*M+1
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u hu hb
  let a := axisATwo u
  let t := axisTailT u
  let E := exp (-t)
  let L := t^4*E
  let W := axisLegendreW n u
  let W₁ := deriv (axisLegendreW n) u
  let W₂ := deriv (deriv (axisLegendreW n)) u
  have hs := sinh_pos_iff.mpr hu
  have ha : 0 < a := (axisA_pos hu).2
  obtain ⟨ht,_,_,hA,hInv⟩ := axis_rho_boundary_geometry hu hb
  have hA' : |a| ≤ 2 := (abs_of_pos ha).trans_le hA
  obtain ⟨hr,hr₁,hr₂⟩ := axisR_rho_boundary_estimates hu hb
  have hR : |axisR u| ≤ 2*t^4 := hr
  have hR₁ : |deriv axisR u| ≤ 8*t^4 := hr₁
  have hR₂ : |deriv (deriv axisR) u| ≤ 60*t^4 := hr₂
  obtain ⟨hw₁,hw₂⟩ := hW' u hu hb
  have hW₁ : |W₁| ≤ B*E := hw₁
  have hW₂ : |W₂| ≤ B*E := hw₂
  have hW₀ : 0 ≤ W := sq_nonneg _
  have hW : |W| ≤ M*E := (abs_of_nonneg hW₀).trans_le (axisLegendreW_large_nome_bound n hu hb)
  have hE : E ≤ 1 := exp_le_one_iff.mpr (by linarith only [ht])
  have hS : (sinh u)⁻¹ ≤ 256 := hInv.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (show (0:ℝ) ≤ 256 by norm_num))
  have hL : 0 ≤ L := by dsimp [L,E]; positivity
  have hRW : |axisR u*W| ≤ 2*M*L := by
    have h := abs_mul_le_bounds hR hW
    dsimp [L]
    nlinarith only [h]
  have hI₁ : |a*(axisR u*W₁)| ≤ 4*B*L := by
    have h := abs_mul_le_bounds hA' (abs_mul_le_bounds hR hW₁)
    dsimp [L]
    nlinarith only [h]
  have hI₂ : |a*(deriv axisR u*W)| ≤ 16*M*L := by
    have h := abs_mul_le_bounds hA' (abs_mul_le_bounds hR₁ hW)
    dsimp [L]
    nlinarith only [h]
  have hI₃ : |a*(axisXiZero u*W)| ≤ 532*M*L := by
    have hXi : |a*axisXi u| ≤ 500*t^4 := axisXi_large_nome_bound hu hb
    have h := abs_mul_le_bounds (abs_xiZero_weight ha.le hXi (abs_mul_le_bounds hA' hR₁)) hW
    rw [← mul_assoc]
    dsimp [L]
    nlinarith only [h]
  have hT₁ : |axisR u*W₂| ≤ 2*B*L := by
    have h := abs_mul_le_bounds hR hW₂
    dsimp [L]
    nlinarith only [h]
  have hT₂ : |deriv axisR u*W₁| ≤ 8*B*L := by
    have h := abs_mul_le_bounds hR₁ hW₁
    dsimp [L]
    nlinarith only [h]
  have hT₃ : |deriv (deriv axisR) u*W| ≤ 60*M*L := by
    have h := abs_mul_le_bounds hR₂ hW
    dsimp [L]
    nlinarith only [h]
  have hT₄ : |axisR u*W/sinh u^2| ≤ 131072*M*L := by
    rw [abs_div,abs_of_nonneg (sq_nonneg (sinh u)),div_eq_mul_inv,← inv_pow]
    have hSq := pow_le_pow_left₀ ((inv_pos.mpr hs).le) hS 2
    have h := mul_le_mul_of_nonneg hRW hSq (abs_nonneg _) (by positivity)
    nlinarith only [h]
  have hAB : |axisAppellBoundary axisR (axisLegendreW n) u| ≤ (10*B+131132*M)*L :=
    (abs_appell_boundary_le n hu).trans (by nlinarith only [hT₁,hT₂,hT₃,hT₄])
  have lift_bound {x A : ℝ} (h : x ≤ A*L) (hAC : A ≤ C) : x ≤ C*t^4*E := by
    have h' := h.trans (mul_le_mul_of_nonneg_right hAC hL)
    dsimp [L] at h'
    nlinarith only [h']
  exact ⟨lift_bound hRW (by dsimp [C]; linarith only [hM,hB]),
    lift_bound hAB (by dsimp [C]; linarith only [hM,hB]),
    lift_bound hI₁ (by dsimp [C]; linarith only [hM,hB]),
    lift_bound hI₂ (by dsimp [C]; linarith only [hM,hB]),
    lift_bound hI₃ (by dsimp [C]; linarith only [hM,hB])⟩

end

end PersymmetricExtremals.Chains.SineContinuum
