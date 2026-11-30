import PersymmetricExtremals.Finite.CosineModel
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Exponential

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
noncomputable section

/-- The strip of Lemma A.8, with `n+1` vertices. -/
def cosineEnvelopeStrip (n : ℕ) : Set ℂ :=
  {θ | |θ.re|≤3*π/4+2/((n:ℝ)+1) ∧ |θ.im|≤2/((n:ℝ)+1)}

private theorem complex_cos_sub_one_bound {z : ℂ} {T : ℝ} (hT : ‖z‖≤T) :
    ‖Complex.cos z-1‖≤(exp T+1)*‖z‖^2 := by
  let w := z*Complex.I
  have hw : ‖w‖=‖z‖ := by rw [show w=z*Complex.I from rfl,norm_mul,Complex.norm_I,mul_one]
  have hW : Complex.cos z=(Complex.exp w+Complex.exp (-w))/2 := by
    unfold Complex.cos
    rw [show (-z)*Complex.I=-w by dsimp only [w]; rw [neg_mul]]
  have hZ : ‖(2:ℂ)‖=2 := by norm_num
  by_cases hs : ‖z‖≤1
  · have hP := Complex.norm_exp_sub_one_sub_id_le (x := w) (by rwa [hw])
    have hM := Complex.norm_exp_sub_one_sub_id_le (x := -w) (by rwa [norm_neg,hw])
    rw [hw] at hP
    rw [norm_neg,hw] at hM
    rw [hW,show (Complex.exp w+Complex.exp (-w))/2-1=
      ((Complex.exp w-1-w)+(Complex.exp (-w)-1-(-w)))/2 by ring,
      norm_div,hZ]
    calc
      _ ≤ (‖Complex.exp w-1-w‖+‖Complex.exp (-w)-1-(-w)‖)/2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      _ ≤ (‖z‖^2+‖z‖^2)/2 := div_le_div_of_nonneg_right (add_le_add hP hM) (by norm_num)
      _ = ‖z‖^2 := by ring
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (by linarith only [exp_pos T])
  · have hP : ‖Complex.exp w‖≤exp T := by
      rw [Complex.norm_exp]
      exact exp_le_exp.mpr ((Complex.re_le_norm w).trans (hw.symm ▸ hT))
    have hM : ‖Complex.exp (-w)‖≤exp T := by
      rw [Complex.norm_exp]
      exact exp_le_exp.mpr ((Complex.re_le_norm (-w)).trans (by rwa [norm_neg,hw]))
    have hC : ‖Complex.cos z‖≤exp T := by
      rw [hW,norm_div,hZ]
      calc
        _ ≤ (‖Complex.exp w‖+‖Complex.exp (-w)‖)/2 :=
          div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
        _ ≤ (exp T+exp T)/2 := div_le_div_of_nonneg_right (add_le_add hP hM) (by norm_num)
        _ = _ := by ring
    calc
      _ ≤ ‖Complex.cos z‖+1 := by simpa only [norm_one] using norm_sub_le (Complex.cos z) 1
      _ ≤ exp T+1 := add_le_add hC le_rfl
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (le_of_not_ge hs) 2)

theorem cosine_envelope_norm_le {n : ℕ} {θ : ℂ} (hθ : θ∈cosineEnvelopeStrip n) : ‖θ‖≤π+4 := by
  have hn : 1≤(n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  calc
    _ ≤ |θ.re|+|θ.im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (3*π/4+2/((n:ℝ)+1))+2/((n:ℝ)+1) := add_le_add hθ.1 hθ.2
    _ ≤ _ := by linarith only [div_le_self (by norm_num : (0:ℝ)≤2) hn,pi_pos]

theorem cosine_envelope_top_quadratic {γ d : ℝ} (hγ : 0<γ) (hd : 0<d)
    {n : ℕ} {θ : ℂ} (hθ : θ∈cosineEnvelopeStrip n) :
    ‖Complex.cos θ-(topNode n γ d:ℂ)‖≤(exp (π+4)+1)*(‖θ‖^2+(γ*step n γ d)^2) := by
  let h := step n γ d
  let T := π+4
  let K := exp T+1
  have hh : 0<h := step_pos hγ hd
  have hγh : γ*h≤π := by
    rw [← size_mul_step (n := n) hγ hd]
    apply mul_le_mul_of_nonneg_right _ hh.le
    unfold size
    linarith only [Nat.cast_nonneg (α := ℝ) n,hd]
  have hCos₀ : ‖Complex.cos θ-1‖≤K*‖θ‖^2 := complex_cos_sub_one_bound (cosine_envelope_norm_le hθ)
  have hCos₁ : ‖(topNode n γ d:ℂ)-1‖≤K*(γ*h)^2 := by
    have hc : ‖((γ*h:ℝ):ℂ)‖≤T := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hγ hh)]
      exact hγh.trans (by dsimp only [T]; linarith)
    have H := complex_cos_sub_one_bound hc
    rw [← Complex.ofReal_cos,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hγ hh)] at H
    exact H
  rw [show Complex.cos θ-(topNode n γ d:ℂ)=(Complex.cos θ-1)-((topNode n γ d:ℂ)-1) by ring]
  exact (norm_sub_le _ _).trans (by rw [mul_add]; exact add_le_add hCos₀ hCos₁)

theorem cosine_envelope_step_mul {γ d : ℝ} (hγ : 0<γ) (hd : 0<d)
    {n m : ℕ} (hm : m≤n) : ((m:ℝ)+1)*step n γ d≤π/min (1:ℝ) (γ+d) := by
  let a := min (1:ℝ) (γ+d)
  let N := (n:ℝ)+1
  let M := (m:ℝ)+1
  let h := step n γ d
  have hh : 0<h := step_pos hγ hd
  have ha : 0<a := lt_min zero_lt_one (add_pos hγ hd)
  have hMN : M≤N := by
    dsimp only [M,N]
    exact_mod_cast Nat.succ_le_succ hm
  have haN : a*N≤size n γ d := by
    dsimp only [N]
    rw [mul_add,mul_one]
    unfold size
    have ha₁ : a*(n:ℝ)≤n := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (γ+d)) (Nat.cast_nonneg n)
    linarith only [ha₁,min_le_right (1:ℝ) (γ+d)]
  change M*h≤π/a
  apply (le_div_iff₀ ha).mpr
  calc
    _ = (a*M)*h := by ring
    _ ≤ (a*N)*h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMN ha.le) hh.le
    _ ≤ size n γ d*h := mul_le_mul_of_nonneg_right haN hh.le
    _ = _ := size_mul_step hγ hd

/-- The two printed small-angle conditions imply the Volterra budget with one fixed constant. -/
theorem cosine_envelope_small_budget {γ d : ℝ} (hγ : 0<γ) (hd : 0<d) :
    ∃ B > (0:ℝ), ∀ n : ℕ, ∀ m≤n, ∀ θ∈cosineEnvelopeStrip n,
      ‖θ‖≤8/((n:ℝ)+1) ∨ ((m:ℝ)+1)*‖θ‖≤2 →
      ‖Complex.cos θ-(topNode n γ d:ℂ)‖*((m:ℝ)+1)^2≤B := by
  let a := min (1:ℝ) (γ+d)
  let T := π+4
  let K := exp T+1
  let B := K*(8^2+(γ*π/a)^2)
  have hK : 0<K := by dsimp only [K]; positivity
  refine ⟨B,by dsimp only [B]; positivity,?_⟩
  intro n m hm θ hθ hsmall
  let N := (n:ℝ)+1
  let M := (m:ℝ)+1
  let h := step n γ d
  have hh : 0<h := step_pos hγ hd
  have hN : 0<N := by dsimp only [N]; positivity
  have hM : 0<M := by dsimp only [M]; positivity
  have hMN : M≤N := by
    dsimp only [M,N]
    exact_mod_cast Nat.succ_le_succ hm
  have hAngle : M*‖θ‖≤8 := by
    rcases hsmall with h|h
    · calc
        _ ≤ N*(8/N) := mul_le_mul hMN h (norm_nonneg _) hN.le
        _ = _ := by field_simp [hN.ne']
    · exact h.trans (by norm_num)
  have hMh : M*h≤π/a := cosine_envelope_step_mul hγ hd hm
  have hMγ : M*(γ*h)≤γ*π/a := by
    rw [mul_left_comm,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hMh hγ.le
  change ‖Complex.cos θ-(topNode n γ d:ℂ)‖*M^2≤B
  have hTriangle : ‖Complex.cos θ-(topNode n γ d:ℂ)‖≤K*(‖θ‖^2+(γ*h)^2) :=
    cosine_envelope_top_quadratic hγ hd hθ
  calc
    _ ≤ (K*(‖θ‖^2+(γ*h)^2))*M^2 := mul_le_mul_of_nonneg_right hTriangle (sq_nonneg _)
    _ = K*((M*‖θ‖)^2+(M*(γ*h))^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (by positivity) hAngle 2)
        (pow_le_pow_left₀ (by positivity) hMγ 2)) hK.le

end
end PersymmetricExtremals.Finite.CosineModel
