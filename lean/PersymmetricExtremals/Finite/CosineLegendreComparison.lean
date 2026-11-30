import PersymmetricExtremals.Finite.CosineLegendreLowerBound
import PersymmetricExtremals.Finite.CosineLegendreUpperBound

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

def legendreRelativeError (hβ : -1 < β) (n : ℕ) (i : Fin (n+1)) : ℝ :=
  (betaModel hβ n).green i i/(shiftedSize β (n+1)*legendreProfile β n i)-1

theorem legendreRelativeError_rev (hβ : -1 < β) (i : Fin (n+1)) :
    legendreRelativeError hβ n i.rev=legendreRelativeError hβ n i := by
  rw [legendreRelativeError,legendreRelativeError,betaModel_diagonal_reflection hβ,legendreProfile_rev hβ]

theorem legendreRelativeError_equation (hβ : -1 < β) (i : Fin (n+1)) :
    (betaModel hβ n).green i i =
      shiftedSize β (n+1)*legendreProfile β n i*(1+legendreRelativeError hβ n i) := by
  let k := legendreScale β n
  let Γ := legendreSample β n i i
  let u := betaGround hβ n i
  have hk := legendreScale_pos hβ n
  have hΓ := legendreSample_diag_pos hβ i
  have hu := betaGround_pos hβ i
  have hN : u^2*(Γ/k) = shiftedSize β (n+1)*legendreProfile β n i := by
    rw [← betaGround_sq_prefactor hβ i]
    change u^2*(Γ/(legendreStep β n/(2*sin (legendreShift β*legendreStep β n))))=
      u^2*(2*sin (legendreShift β*legendreStep β n)/legendreStep β n)*Γ
    rw [div_div_eq_mul_div]
    ring
  have hpos : 0 < shiftedSize β (n+1)*legendreProfile β n i :=
    hN ▸ mul_pos (sq_pos_of_pos hu) (div_pos hΓ hk)
  unfold legendreRelativeError
  let G := (betaModel hβ n).green i i
  let P := shiftedSize β (n+1)*legendreProfile β n i
  change G = P*(1+(G/P-1))
  rw [show 1+(G/P-1)=G/P by ring,← mul_div_assoc,mul_div_cancel_left₀ _ hpos.ne']

private theorem legendreStep_size_bound (hβ : -1 < β) (n : ℕ) :
    legendreStep β n ≤ (4*π/3)/((n:ℝ)+1) := by
  let v := legendreShift β
  let h := legendreStep β n
  have hv : (3/8:ℝ) ≤ v := by
    unfold v legendreShift center betaRight
    linarith only [hβ]
  have hh := legendreStep_pos hβ n
  have hN : 0 < (n:ℝ)+1 := by positivity
  have hs : (3/4)*((n:ℝ)+1) ≤ (n:ℝ)+2*v := by
    linarith only [hv,Nat.cast_nonneg (α := ℝ) n]
  have hs' := mul_le_mul_of_nonneg_right hs hh.le
  rw [legendreStep_mul hβ n] at hs'
  apply (le_div_iff₀ hN).mpr
  nlinarith only [hs']

theorem legendreRelativeError_half_bound (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ i : Fin (n+1),
      legendreNode β n i ≤ π/2 →
      |legendreRelativeError hβ n i| ≤
        C*(log ((n:ℝ)+1)/((n:ℝ)+1)^2+1/((i.val:ℝ)+1)^2) := by
  obtain ⟨A,hA,hA'⟩ := legendreNetwork_residual_bound hβ
  obtain ⟨B,hB,hB'⟩ := legendreResistance_upper hβ
  obtain ⟨F,hF,hF'⟩ := legendreLog_node_bound hβ
  let D := A+B*F+B
  let K := max ((4*π/3)^2) (1:ℝ)
  let C := (4/π)*D*K
  have hD : 0 < D := by dsimp only [D]; positivity
  have hK : 0 < K := one_pos.trans_le (le_max_right _ _)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n hn i hi
  let t := legendreNode β n i
  let ℓ := legendreLog t
  let h := legendreStep β n
  let Γ := kernel t t
  let k := legendreScale β n
  let N₀ := (n:ℝ)+1
  let T := log N₀
  let u := 1/((i.val:ℝ)+1)^2
  let w := ℓ*h^2*T
  let E := D*(w+u)
  let Q := networkQuadratic (betaModel hβ n) (betaGround hβ n) (legendreSample β n i)
  let ρ := (betaModel hβ n).green i i/(betaGround hβ n i)^2
  have hk := legendreScale_pos hβ n
  have hΓ : 0 < Γ := legendreSample_diag_pos hβ i
  have hQ := legendreTrial_form_pos hβ i
  have hρ := legendreTrial_lower hβ i
  have hN₀ : 0 < N₀ := by dsimp [N₀]; positivity
  have hT : 0 ≤ T := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have ht := legendreNode_mem hβ i
  have hℓ₁ : 1 ≤ ℓ := legendreLog_ge_one ht.1 ht.2.le
  have hℓ : 0 < ℓ := one_pos.trans_le hℓ₁
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hE : 0 ≤ E := mul_nonneg hD.le (add_nonneg hw hu)
  have hΓ' := (kernel_log_diagonal ⟨ht.1,hi⟩).1
  have hcmp : ℓ^2*h^2 ≤ F*w := by
    have he := mul_le_mul_of_nonneg_left (hF' n hn i) (show 0 ≤ ℓ*h^2 by positivity)
    change ℓ*h^2*ℓ ≤ ℓ*h^2*(F*T) at he
    dsimp only [w]
    nlinarith only [he]
  have hq : Q ≤ k*(Γ+E) := by
    have H := (abs_le.mp (hA' n hn i hi)).2
    change Q-k*Γ ≤ k*A*(w+u) at H
    have HD : A*(w+u) ≤ E := by
      apply mul_le_mul_of_nonneg_right _ (add_nonneg hw hu)
      dsimp only [D]
      linarith only [mul_nonneg hB.le hF.le,hB]
    have HM := mul_le_mul_of_nonneg_left HD hk.le
    nlinarith only [H,HM]
  have hupper : ρ ≤ (Γ+E)/k := by
    refine (hB' n hn i hi).trans (div_le_div_of_nonneg_right (add_le_add (show Γ ≤ Γ from le_rfl) ?_) hk.le)
    have hc := mul_le_mul_of_nonneg_left (add_le_add hcmp (show u ≤ u from le_rfl)) hB.le
    have hc' : B*(F*w+u) ≤ E := by
      have H₁ := mul_le_mul_of_nonneg_right (show B*F ≤ D by dsimp [D]; linarith only [hA,hB]) hw
      have H₂ := mul_le_mul_of_nonneg_right (show B ≤ D by
        dsimp only [D]
        linarith only [hA,mul_nonneg hB.le hF.le]) hu
      dsimp only [E]
      nlinarith only [H₁,H₂]
    exact hc.trans hc'
  have HE := legendre_relative_bounds hk hΓ hE hQ hq hρ hupper
  have err : legendreRelativeError hβ n i = ρ/(Γ/k)-1 := by
    have he : shiftedSize β (n+1)*legendreProfile β n i=(betaGround hβ n i)^2*(Γ/k) := by
      rw [← betaGround_sq_prefactor hβ i]
      change (betaGround hβ n i)^2*(2*sin (legendreShift β*h)/h)*Γ =
        (betaGround hβ n i)^2*(Γ/(h/(2*sin (legendreShift β*h))))
      rw [div_div_eq_mul_div]
      ring
    change (betaModel hβ n).green i i/(shiftedSize β (n+1)*legendreProfile β n i)-1 =
      ((betaModel hβ n).green i i/(betaGround hβ n i)^2)/(Γ/k)-1
    rw [div_div,he]
  rw [err]
  refine HE.trans ?_
  have hΓ₀ : 0 < (π/4)*ℓ := by positivity
  have hu' : u/ℓ ≤ u := by
    simpa only [div_one] using (div_le_div_of_nonneg_left hu one_pos hℓ₁)
  have hstep : h^2 ≤ (4*π/3)^2/N₀^2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (legendreStep_pos hβ n).le (legendreStep_size_bound hβ n) 2
  have hsc : h^2*T ≤ K*(T/N₀^2) := by
    calc
      _ ≤ ((4*π/3)^2/N₀^2)*T := mul_le_mul_of_nonneg_right hstep hT
      _ = (4*π/3)^2*(T/N₀^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have huc : u ≤ K*u := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right ((4*π/3)^2) (1:ℝ)) hu
  calc
    E/Γ ≤ E/((π/4)*ℓ) := div_le_div_of_nonneg_left hE hΓ₀ hΓ'
    _ = (4/π)*D*(h^2*T+u/ℓ) := by
      dsimp only [E,w]
      field_simp [pi_ne_zero,hℓ.ne']
    _ ≤ (4/π)*D*(K*(T/N₀^2)+K*u) :=
      mul_le_mul_of_nonneg_left (add_le_add hsc (hu'.trans huc)) (by positivity)
    _ = _ := by dsimp only [C]; ring

theorem legendreRelativeError_bound (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      |legendreRelativeError hβ n i| ≤
        C*(log ((n:ℝ)+1)/((n:ℝ)+1)^2+1/((i.val:ℝ)+1)^2+
          1/((n:ℝ)+1-(i.val:ℝ))^2) := by
  obtain ⟨B,hB,hB'⟩ := legendreRelativeError_half_bound hβ
  let C := B+|legendreRelativeError hβ 0 0|+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hBC : B ≤ C := by dsimp [C]; linarith only [abs_nonneg (legendreRelativeError hβ 0 0)]
  refine ⟨C,hC,?_⟩
  intro n i
  rcases n with _ | n
  · have hv : i.val=0 := by have := i.isLt; omega
    have h : i=(0 : Fin 1) := Fin.ext hv
    rw [h]
    norm_num
    dsimp only [C]
    linarith only [hB,abs_nonneg (legendreRelativeError hβ 0 0)]
  have hn : 0 < n+1 := Nat.succ_pos n
  let N := (((n+1:ℕ):ℝ)+1)
  let T := log N/N^2
  let L := 1/((i.val:ℝ)+1)^2
  let R := 1/(N-(i.val:ℝ))^2
  have ht : 0 ≤ T := div_nonneg (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) (sq_nonneg _)
  have hl : 0 ≤ L := by dsimp [L]; positivity
  have hr : 0 ≤ R := by dsimp [R]; positivity
  have hconst : B*(T+L+R) ≤ C*(T+L+R) :=
    mul_le_mul_of_nonneg_right hBC (add_nonneg (add_nonneg ht hl) hr)
  change |legendreRelativeError hβ (n+1) i| ≤ C*(T+L+R)
  by_cases hi : legendreNode β (n+1) i ≤ π/2
  · have H : |legendreRelativeError hβ (n+1) i| ≤ B*(T+L) := hB' (n+1) hn i hi
    exact H.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) hB.le).trans hconst)
  · have hi' : legendreNode β (n+1) i.rev ≤ π/2 := by
      rw [legendreNode_rev hβ]
      linarith only [lt_of_not_ge hi]
    have he : (i.rev.val:ℝ)+1=N-(i.val:ℝ) := by
      dsimp only [N]
      rw [Fin.val_rev,show n+1+1-(i.val+1)=n+1-i.val by omega,
        Nat.cast_sub (show i.val ≤ n+1 from Nat.le_of_lt_succ i.isLt)]
      ring
    have H := hB' (n+1) hn i.rev hi'
    rw [legendreRelativeError_rev hβ,he] at H
    change |legendreRelativeError hβ (n+1) i| ≤ B*(T+R) at H
    have H' := mul_le_mul_of_nonneg_left (show T+R ≤ T+L+R by linarith only [hl]) hB.le
    exact H.trans (H'.trans hconst)

end
end PersymmetricExtremals.Finite.CosineModel
