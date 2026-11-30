import PersymmetricExtremals.Chains.SineContinuum.LegendreFormSmoothness
import PersymmetricExtremals.Chains.SineContinuum.LegendreWeightedBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

namespace PersymmetricExtremals.Chains.SineContinuum.LegendreForm

open Real Set Filter
open scoped Topology
noncomputable section

def angularDensity (s : ℝ) : ℝ := sin s*leftMode s*rightMode s

private def scaledLeft (s : ℝ) : ℝ := sin s*leftMode s
private def scaledLeftFirst (s : ℝ) : ℝ :=
  cos s*leftMode s + sin s*leftFirst s
private def scaledLeftSecond (s : ℝ) : ℝ :=
  -sin s*leftMode s + 2*cos s*leftFirst s + sin s*leftSecond s

private theorem scaledLeft_hasDerivAt {s : ℝ} (hs : s ∈ Ioo (0:ℝ) π) :
    HasDerivAt scaledLeft (scaledLeftFirst s) s :=
  (hasDerivAt_sin s).mul (leftMode_hasDerivAt ⟨hs.1.le,hs.2⟩)

private theorem scaledLeftFirst_hasDerivAt {s : ℝ} (hs : s ∈ Ioo (0:ℝ) π) :
    HasDerivAt scaledLeftFirst (scaledLeftSecond s) s := by
  unfold scaledLeftFirst scaledLeftSecond
  convert (((hasDerivAt_cos s).mul (leftMode_hasDerivAt ⟨hs.1.le,hs.2⟩)).add
    ((hasDerivAt_sin s).mul (leftFirst_hasDerivAt ⟨hs.1.le,hs.2⟩))) using 1
  ring

private def angularDensityFirst (s : ℝ) : ℝ :=
  scaledLeftFirst s*rightMode s+scaledLeft s*rightFirst s

private def angularDensitySecond (s : ℝ) : ℝ :=
  scaledLeftSecond s*rightMode s+2*scaledLeftFirst s*rightFirst s+scaledLeft s*leftSecond (π-s)

theorem angularDensity_hasDerivAt {s : ℝ} (hs : s ∈ Ioo (0:ℝ) π) :
    HasDerivAt angularDensity (angularDensityFirst s) s :=
  (scaledLeft_hasDerivAt hs).mul (rightMode_hasDerivAt ⟨hs.1,hs.2.le⟩)

theorem angularDensityFirst_hasDerivAt {s : ℝ} (hs : s ∈ Ioo (0:ℝ) π) :
    HasDerivAt angularDensityFirst (angularDensitySecond s) s := by
  unfold angularDensityFirst angularDensitySecond
  convert (((scaledLeftFirst_hasDerivAt hs).mul (rightMode_hasDerivAt ⟨hs.1,hs.2.le⟩)).add
    ((scaledLeft_hasDerivAt hs).mul (rightFirst_hasDerivAt ⟨hs.1,hs.2.le⟩))) using 1
  ring

theorem angularDensity_sq_second {s : ℝ} (hs : s ∈ Ioo (0:ℝ) π) :
    iteratedDeriv 2 (fun x => (angularDensity x)^2) s =
      2*(angularDensityFirst s)^2+2*angularDensity s*angularDensitySecond s := by
  have hd : deriv (fun x => (angularDensity x)^2) =ᶠ[𝓝 s]
      (fun x => 2*angularDensity x*angularDensityFirst x) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    change deriv (angularDensity^2) x = 2*angularDensity x*angularDensityFirst x
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using
      ((angularDensity_hasDerivAt hx).pow 2).deriv
  rw [show iteratedDeriv 2 (fun x => (angularDensity x)^2) s =
      deriv (deriv (fun x => (angularDensity x)^2)) s by
      simp only [iteratedDeriv_succ,iteratedDeriv_zero],hd.deriv_eq]
  have h := (((angularDensity_hasDerivAt hs).const_mul 2).mul (angularDensityFirst_hasDerivAt hs)).deriv
  convert h using 1
  ring

theorem sineDensity_eq_angularDensity {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    sineDensity t = angularDensity (π*t) := by
  rw [profile_eq_kernel ht,kernel_diagonal]
  unfold angularDensity
  field_simp [pi_ne_zero]

theorem angularDensity_reflect (s : ℝ) : angularDensity (π-s)=angularDensity s := by
  unfold angularDensity rightMode
  rw [sin_pi_sub,show π-(π-s)=s by ring]
  ring

theorem angularDensity_contDiffOn_three : ContDiffOn ℝ 3 angularDensity (Ioo (0:ℝ) π) := by
  let t := π/2
  have ht : t ∈ Ioo (0:ℝ) π := ⟨by dsimp [t]; positivity,by dsimp [t]; linarith [pi_pos]⟩
  let A := (π/2)*rightMode t
  let B := (π/2)*leftMode t
  have hA : 0 < A := mul_pos (by positivity)
    (zero_lt_one.trans_le (rightMode_log_upper ⟨ht.1,ht.2.le⟩).1)
  have hB : 0 < B := mul_pos (by positivity)
    (zero_lt_one.trans_le (leftMode_log_upper ⟨ht.1.le,ht.2⟩).1)
  have hL : ContDiffOn ℝ 3 leftMode (Ioo (0:ℝ) π) := by
    refine ((contDiffOn_const (c := A⁻¹)).mul (leftKernelBranch_contDiffOn_three t)).congr ?_
    intro s _
    change leftMode s = A⁻¹*(A*leftMode s)
    rw [← mul_assoc,inv_mul_cancel₀ hA.ne',one_mul]
  have hR : ContDiffOn ℝ 3 rightMode (Ioo (0:ℝ) π) := by
    refine ((contDiffOn_const (c := B⁻¹)).mul (rightKernelBranch_contDiffOn_three t)).congr ?_
    intro s _
    change rightMode s = B⁻¹*(B*rightMode s)
    rw [← mul_assoc,inv_mul_cancel₀ hB.ne',one_mul]
  exact (contDiff_sin.contDiffOn.mul hL).mul hR

theorem angularDensity_sq_second_reflection (s : ℝ) :
    iteratedDeriv 2 (fun x => (angularDensity x)^2) (π-s) =
      iteratedDeriv 2 (fun x => (angularDensity x)^2) s := by
  let P (x : ℝ) := (angularDensity x)^2
  have he : (fun x => P (π-x)) = P := by
    funext x
    exact congrArg (fun y : ℝ => y^2) (angularDensity_reflect x)
  have h := congrFun (iteratedDeriv_comp_const_sub (n := 2) (f := P) (s := π)) s
  rw [he] at h
  change iteratedDeriv 2 P (π-s) = iteratedDeriv 2 P s
  norm_num [smul_eq_mul] at h
  exact h.symm

private theorem scaledLeft_bounds :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (0:ℝ) (π/2),
      |scaledLeft s| ≤ 2*s ∧ |scaledLeftFirst s| ≤ C ∧ |scaledLeftSecond s| ≤ C := by
  obtain ⟨D,hD,hD'⟩ := leftMode_uniform_derivative_bounds
  let C := 4+3*π+4*D/π^2
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro s hs
  have hs' : s ∈ Ioo (0:ℝ) π := ⟨hs.1,by linarith only [hs.2,pi_pos]⟩
  have hp : π/2 ≤ π-s := by linarith only [hs.2]
  have hp' : 0 < π/2 := by positivity
  have hL : |leftMode s| ≤ 2 := by
    rw [abs_of_nonneg (zero_le_one.trans (leftMode_log_upper ⟨hs.1.le,hs'.2⟩).1)]
    exact leftMode_small_upper ⟨hs.1.le,hs.2⟩
  have hL₁ : |leftFirst s| ≤ s := by
    rw [← (leftMode_derivatives_closed ⟨hs.1.le,hs'.2⟩).1]
    exact leftMode_small_slope ⟨hs.1.le,hs.2⟩
  have hL₂ : |leftSecond s| ≤ 4*D/π^2 := by
    refine ((hD' s hs').2.1).trans ?_
    calc
      _ ≤ D/(π/2)^2 := div_le_div_of_nonneg_left hD.le (sq_pos_of_pos hp')
        (pow_le_pow_left₀ hp'.le hp 2)
      _ = _ := by ring
  have hsin := (sin_pos_of_pos_of_lt_pi hs.1 hs'.2).le
  have h₀ : |sin s*leftMode s| ≤ 2*s := by
    rw [abs_mul,abs_of_nonneg hsin]
    calc
      _ ≤ s*2 := mul_le_mul (sin_le hs.1.le) hL (abs_nonneg _) hs.1.le
      _ = _ := by ring
  have h₁ : |cos s*leftMode s| ≤ 2 := by
    rw [abs_mul]
    calc
      _ ≤ 1*2 := mul_le_mul (abs_cos_le_one s) hL (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h₂ : |sin s*leftFirst s| ≤ s := by
    rw [abs_mul,abs_of_nonneg hsin]
    simpa only [one_mul] using mul_le_mul (sin_le_one s) hL₁ (abs_nonneg _) zero_le_one
  have h₃ : |2*cos s*leftFirst s| ≤ 2*s := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul (abs_cos_le_one s) hL₁ (abs_nonneg _) zero_le_one
    simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)
  have h₄ : |sin s*leftSecond s| ≤ 4*D/π^2 := by
    rw [abs_mul,abs_of_nonneg hsin]
    simpa only [one_mul] using mul_le_mul (sin_le_one s) hL₂ (abs_nonneg _) zero_le_one
  have hD₀ : 0 ≤ 4*D/π^2 := by positivity
  refine ⟨h₀,?_,?_⟩
  · apply (abs_add_le _ _).trans
    dsimp only [C]
    linarith only [h₁,h₂,hs.2,pi_pos,hD₀]
  · apply ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    have h := h₀
    rw [neg_mul,abs_neg]
    dsimp only [C]
    linarith only [h,h₃,h₄,hs.2,pi_pos]

theorem angularDensity_bounds :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (0:ℝ) (π/2),
      |angularDensity s| ≤ 2*s*legendreLog s ∧
      |iteratedDeriv 2 (fun x => (angularDensity x)^2) s| ≤ C*(legendreLog s)^2 := by
  obtain ⟨A,hA,hA'⟩ := scaledLeft_bounds
  obtain ⟨B,hB,hB'⟩ := leftMode_uniform_derivative_bounds
  let K₁ := A+2*B
  let K₂ := A*π+2*A*B+2*B
  let C := 2*K₁^2+4*K₂
  refine ⟨C,by dsimp [C,K₂]; positivity,?_⟩
  intro s hs
  let L := legendreLog s
  have hs' : s ∈ Ioo (0:ℝ) π := ⟨hs.1,by linarith only [hs.2,pi_pos]⟩
  have hL : 1 ≤ L := legendreLog_ge_one hs.1 hs'.2.le
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hs₀ : 0 < s := hs.1
  have h2s : 0 ≤ 2*s := by positivity
  obtain ⟨h₀,h₁,h₂⟩ := hA' s hs
  have hR : |rightMode s| ≤ L := by
    obtain ⟨hp,hu⟩ := rightMode_log_upper ⟨hs.1,hs'.2.le⟩
    rw [abs_of_nonneg (zero_le_one.trans hp)]
    exact hu
  have href : π-s ∈ Ioo (0:ℝ) π := ⟨sub_pos.mpr hs'.2,sub_lt_self _ hs.1⟩
  have hR₁ : |rightFirst s| ≤ B/s := by
    unfold rightFirst
    simpa only [abs_neg,sub_sub_cancel] using (hB' (π-s) href).1
  have hR₂ : |leftSecond (π-s)| ≤ B/s^2 := by
    simpa only [sub_sub_cancel] using (hB' (π-s) href).2.1
  have hP : |angularDensity s| ≤ 2*s*L := by
    change |scaledLeft s*rightMode s| ≤ _
    rw [abs_mul]
    exact mul_le_mul h₀ hR (abs_nonneg _) h2s
  have hP₁ : |angularDensityFirst s| ≤ K₁*L := by
    unfold angularDensityFirst
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    calc
      _ ≤ A*L+(2*s)*(B/s) := add_le_add
        (mul_le_mul h₁ hR (abs_nonneg _) hA.le) (mul_le_mul h₀ hR₁ (abs_nonneg _) h2s)
      _ = A*L+2*B := by field_simp [hs.1.ne']
      _ ≤ _ := by
        have hl := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*B by positivity)
        dsimp only [K₁]
        nlinarith only [hl]
  have hP₂ : |angularDensitySecond s| ≤ K₂/s := by
    unfold angularDensitySecond
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hU₁ := mul_le_mul h₂ hR (abs_nonneg _) hA.le
    have hU₂ := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤2)) hR₁
      (abs_nonneg _) (by positivity)
    have hU₃ := mul_le_mul h₀ hR₂ (abs_nonneg _) h2s
    have hu := (add_le_add (add_le_add hU₁ hU₂) hU₃)
    refine hu.trans ?_
    calc
      _ ≤ A*(π/s)+(2*A)*(B/s)+(2*s)*(B/s^2) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (legendreLog_le_pi_div hs.1) hA.le)
          le_rfl) le_rfl
      _ = _ := by dsimp only [K₂]; field_simp [hs.1.ne']
  refine ⟨hP,?_⟩
  rw [angularDensity_sq_second hs']
  refine (abs_add_le _ _).trans ?_
  have hx : 0 ≤ 2*(angularDensityFirst s)^2 := by positivity
  simp only [abs_of_nonneg hx,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hsq : (angularDensityFirst s)^2 ≤ (K₁*L)^2 := by
    rw [← sq_abs (angularDensityFirst s)]
    exact pow_le_pow_left₀ (abs_nonneg _) hP₁ 2
  have hmul : 2*|angularDensity s| *|angularDensitySecond s| ≤ (2*(2*s*L))*(K₂/s) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hP₂ (abs_nonneg _) (by positivity)
  calc
    _ ≤ 2*(K₁*L)^2+(2*(2*s*L))*(K₂/s) :=
      add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num)) hmul
    _ = 2*K₁^2*L^2+4*K₂*L := by field_simp [hs.1.ne']; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4*K₂*L by dsimp [K₂]; positivity)
      dsimp only [C]
      nlinarith only [h]

theorem sineDensity_left_bounds :
    ∃ C > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) (1/2),
      |sineDensity t| ≤ (2*π)*t*log (exp 1/t) ∧
      |iteratedDeriv 2 (fun u => (sineDensity u)^2) t| ≤ C*(log (exp 1/t))^2 := by
  obtain ⟨D,hD,hD'⟩ := angularDensity_bounds
  refine ⟨D*π^2,by positivity,?_⟩
  intro t ht
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_lt (by norm_num)⟩
  let f (u : ℝ) := π*u
  let g (s : ℝ) := (angularDensity s)^2
  let s := f t
  have hs : s ∈ Ioc (0:ℝ) (π/2) := ⟨mul_pos pi_pos ht.1,by
    have h := mul_le_mul_of_nonneg_left ht.2 pi_pos.le
    dsimp [s,f]
    linarith only [h]⟩
  have hlog : legendreLog s=log (exp 1/t) := by
    have he : π/s=1/t := by dsimp [s,f]; field_simp [pi_ne_zero,ht.1.ne']
    unfold legendreLog
    rw [he,log_div (by norm_num : (1:ℝ) ≠ 0) ht.1.ne',
      log_div (exp_ne_zero _) ht.1.ne',log_one,log_exp,zero_sub,sub_eq_add_neg]
  have hs' : s ∈ Ioo (0:ℝ) π := ⟨hs.1,by linarith only [hs.2,pi_pos]⟩
  have hg : ContDiffAt ℝ 2 g (f t) := by
    have H := angularDensity_contDiffOn_three.contDiffAt (isOpen_Ioo.mem_nhds hs')
    exact (H.of_le (by norm_num)).pow 2
  have hf : ContDiffAt ℝ 2 f t := by dsimp [f]; fun_prop
  have hf' : deriv f = fun _ => π := by
    funext x
    simpa only [f,id_eq,mul_one] using ((hasDerivAt_id x).const_mul π).deriv
  have hf'' : iteratedDeriv 2 f t=0 := by
    have H : iteratedDeriv 2 f t=deriv (deriv f) t := by simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    rw [H,hf',deriv_const]
  have he : (fun u => (sineDensity u)^2) =ᶠ[𝓝 t] g∘f := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with u hu
    change (sineDensity u)^2=(angularDensity (π*u))^2
    rw [sineDensity_eq_angularDensity hu]
  constructor
  · rw [sineDensity_eq_angularDensity ht']
    have h := (hD' s hs).1
    rw [hlog] at h
    change |angularDensity s| ≤ _
    rw [show 2*π*t*log (exp 1/t)=2*s*log (exp 1/t) by dsimp [s,f]; ring]
    exact h
  rw [he.iteratedDeriv_eq 2,iteratedDeriv_comp_two hg hf,hf',hf'',mul_zero,add_zero,
    abs_mul,abs_of_nonneg (sq_nonneg π)]
  have H := mul_le_mul_of_nonneg_right (hD' s hs).2 (sq_nonneg π)
  rw [hlog] at H
  refine H.trans_eq ?_
  ring

end
end PersymmetricExtremals.Chains.SineContinuum.LegendreForm
