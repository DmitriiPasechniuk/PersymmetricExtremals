import PersymmetricExtremals.Finite.CosineLargeAngleStep
import PersymmetricExtremals.Finite.CosineVolterraSmallPolynomials
import Mathlib.Algebra.Order.Floor.Semiring

namespace PersymmetricExtremals.Finite.CosineModel

open Real Chains Set
noncomputable section

theorem cosine_large_start_index {r : ℝ} (hr : 0<r) {m : ℕ} (hm : 0<m)
    (hϑ : 2<((m:ℝ)+1)*r) :
    let k := ⌊1/r⌋₊
    k<m ∧ (k:ℝ)*r≤1 ∧ 1≤((k:ℝ)+1)*r := by
  dsimp only
  let k := ⌊1/r⌋₊
  have hk : (k:ℝ)*r≤1 := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity))
  have hNext : 1≤((k:ℝ)+1)*r := ((div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (1/r))).le
  refine ⟨?_,hk,hNext⟩
  by_contra! h
  have hmk : (m:ℝ)≤k := by exact_mod_cast h
  have hMr : (m:ℝ)*r≤1 := (mul_le_mul_of_nonneg_right hmk hr.le).trans hk
  have h1m : (1:ℝ)≤m := by exact_mod_cast Nat.succ_le_of_lt hm
  have hRM : r≤(m:ℝ)*r := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1m hr.le
  have hr₁ : r≤1 := hRM.trans hMr
  nlinarith only [hϑ,hMr,hr₁]

private theorem complex_exp_sub_one_relative {z : ℂ} {T : ℝ} (hz : ‖z‖≤T) :
    ‖Complex.exp z-1‖≤(exp T+2)*‖z‖ := by
  by_cases h : ‖z‖≤1
  · exact (Complex.norm_exp_sub_one_le h).trans
      (mul_le_mul_of_nonneg_right (by linarith only [exp_pos T]) (norm_nonneg _))
  · have h₁ : ‖Complex.exp z‖≤exp T := by
      rw [Complex.norm_exp]
      exact exp_le_exp.mpr ((Complex.re_le_norm _).trans hz)
    calc
      _ ≤ ‖Complex.exp z‖+1 := by simpa only [norm_one] using norm_sub_le (Complex.exp z) 1
      _ ≤ exp T+1 := add_le_add h₁ le_rfl
      _ ≤ exp T+2 := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_of_not_ge h)

theorem cosine_phase_sub_one_bound {θ : ℂ} (hθ : ‖θ‖≤π+4) :
    ‖cosinePhasePlus θ-1‖≤(exp (π+4)+2)*‖θ‖ ∧
      ‖cosinePhaseMinus θ-1‖≤(exp (π+4)+2)*‖θ‖ := by
  have hP : ‖θ*Complex.I‖=‖θ‖ := by rw [norm_mul,Complex.norm_I,mul_one]
  have hM : ‖(-θ)*Complex.I‖=‖θ‖ := by rw [norm_mul,norm_neg,Complex.norm_I,mul_one]
  constructor
  · have h : ‖θ*Complex.I‖≤π+4 := hP.symm ▸ hθ
    simpa only [cosinePhasePlus,hP] using complex_exp_sub_one_relative h
  · have h : ‖(-θ)*Complex.I‖≤π+4 := hM.symm ▸ hθ
    simpa only [cosinePhaseMinus,hM] using complex_exp_sub_one_relative h

/-- The amplitude at the first index of the large-angle iteration. -/
theorem cosine_oscillation_initial_bound {γ d : ℝ} (hγ : 0<γ) (hd : 0<d) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ m≤n, 0<m → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      ∀ θ∈cosineEnvelopeStrip n, 2<((m:ℝ)+1)*‖θ‖ →
      let k := ⌊1/‖θ‖⌋₊
      let p (j : ℕ) := complexModelValue n hγ hd j (Complex.cos θ)
      cosineOscillationNorm θ p k≤C*‖θ‖^(1-γ) := by
  let T := π+4
  let E := exp T+2
  let a := min (1:ℝ) (γ+d)
  let B := (exp T+1)*((1+2*T)^2+(γ*π/a)^2)
  obtain ⟨A,hA,hSmall⟩ := cosine_volterra_small_polynomials hγ hd B
  obtain ⟨G,hG,hGround,_⟩ := cosine_uniform_ground hγ hd
  let C := 2*A*(1+E*G*(1+T))*(1+T)^(|γ-1|)
  have hT : 0<T := by dsimp only [T]; positivity
  have hE : 0<E := by dsimp only [E]; positivity
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro n m hm hm₀ hRange θ hθ hLarge
  dsimp only
  let r := ‖θ‖
  let k := ⌊1/r⌋₊
  let x := (k:ℝ)+1
  let L := (k:ℝ)+2
  let h := step n γ d
  let p (j : ℕ) := complexModelValue n hγ hd j (Complex.cos θ)
  let u (j : ℕ) := complexModelValue n hγ hd j (topNode n γ d:ℂ)
  have hM : 0<(m:ℝ)+1 := by positivity
  have hr : 0<r := by
    have H : 0<((m:ℝ)+1)*r := zero_lt_two.trans hLarge
    exact pos_of_mul_pos_right H hM.le
  obtain ⟨hk,hr₀,hr₁⟩ := cosine_large_start_index hr hm₀ hLarge
  have hx : 0<x := by dsimp only [x]; positivity
  have hR : r≤T := cosine_envelope_norm_le hθ
  have hX : x*r≤1+T := by dsimp only [x]; rw [add_mul,one_mul]; linarith only [hr₀,hR]
  have hL : L*r≤1+2*T := by dsimp only [L]; rw [add_mul]; linarith only [hr₀,hR]
  have hkN : k+1≤n := (Nat.succ_le_of_lt hk).trans hm
  have hkRange : (((k+1:ℕ):ℝ))≤((n:ℝ)+1)/2+2 := by
    have H : ((k+1:ℕ):ℝ)≤(m:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    exact H.trans (hRange.trans (by linarith))
  have hScale : L*(γ*h)≤γ*π/a := by
    have H := cosine_envelope_step_mul hγ hd hkN
    have he : (((k+1:ℕ):ℝ)+1)=L := by dsimp only [L]; push_cast; ring
    rw [he] at H
    rw [mul_left_comm,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left H hγ.le
  have hBudget : ‖Complex.cos θ-(topNode n γ d:ℂ)‖*(((k+1:ℕ):ℝ)+1)^2≤B := by
    have he : (((k+1:ℕ):ℝ)+1)=L := by dsimp only [L]; push_cast; ring
    rw [he]
    refine (mul_le_mul_of_nonneg_right (cosine_envelope_top_quadratic hγ hd hθ) (sq_nonneg L)).trans ?_
    change ((exp T+1)*(r^2+(γ*h)^2))*L^2≤B
    rw [show ((exp T+1)*(r^2+(γ*h)^2))*L^2=(exp T+1)*((L*r)^2+(L*(γ*h))^2) by ring]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (by positivity) hL 2)
        (pow_le_pow_left₀ (by
          dsimp only [L,h]
          exact mul_nonneg (by positivity) (mul_nonneg hγ.le (step_pos hγ hd).le)) hScale 2))
      (by positivity)
  obtain ⟨hVal,hDiff⟩ := hSmall n (k+1) hkN hkRange (Complex.cos θ) hBudget
  have hp : ‖p k‖≤A*G*x^γ := by
    let i : Fin (n+1) := ⟨k,Nat.lt_succ_of_le ((Nat.le_succ k).trans hkN)⟩
    have hU : u k=(ground n γ d hγ hd i:ℂ) := complexModelValue_top hγ hd i
    have hPos : 0<ground n γ d hγ hd i := groundState_pos (model n γ d hγ hd) (model_irreducible hγ hd) i
    have hRange' : (i.val:ℝ)≤((n:ℝ)+1)/2+2 := by
      have H : (i.val:ℝ)≤((k+1:ℕ):ℝ) := by dsimp only [i]; exact_mod_cast Nat.le_succ k
      exact H.trans hkRange
    have h := hVal k (Nat.le_succ k)
    change ‖p k‖≤A*‖u k‖ at h
    rw [hU,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hPos] at h
    exact h.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hGround n i hRange').2 hA.le)
  have hp' : ‖p (k+1)-p k‖≤A*x^(γ-1) := hDiff k (Nat.lt_succ_self _)
  obtain ⟨hphaseP,hphaseM⟩ := cosine_phase_sub_one_bound hR
  have hprod {e : ℂ} (he : ‖e-1‖≤E*r) :
      ‖p (k+1)-e*p k‖≤A*x^(γ-1)+(E*r)*(A*G*x^γ) := by
    rw [show p (k+1)-e*p k=(p (k+1)-p k)-(e-1)*p k by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add hp' (mul_le_mul he hp (norm_nonneg _) (by positivity))
  have hα : cosineOscillationNorm θ p k≤2*A*(1+E*G*(1+T))*x^(γ-1) := by
    have H := add_le_add (hprod hphaseP) (hprod hphaseM)
    change cosineOscillationNorm θ p k≤_ at H
    refine H.trans ?_
    have hpow : x^γ=x^(γ-1)*x := by
      calc
        _ = x^((γ-1)+1) := by rw [sub_add_cancel]
        _ = _ := by rw [rpow_add hx,rpow_one]
    rw [hpow]
    have hU : E*G*(x*r)≤E*G*(1+T) := mul_le_mul_of_nonneg_left hX (by positivity)
    have hl : 0≤2*A*x^(γ-1) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hU hl]
  have hPow : x^(γ-1)≤(1+T)^(|γ-1|)*r^(1-γ) := by
    have hPi : (x*r)^(γ-1)≤(1+T)^(|γ-1|) :=
      (rpow_le_rpow_of_exponent_le hr₁ (le_abs_self (γ-1))).trans
      (rpow_le_rpow (by positivity) hX (abs_nonneg _))
    calc
      _ = (x*r)^(γ-1)*r^(1-γ) := by
        rw [mul_rpow hx.le hr.le,mul_assoc,← rpow_add hr,show γ-1+(1-γ)=0 by ring,rpow_zero,mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hPi (rpow_nonneg hr.le _)
  change cosineOscillationNorm θ p k≤C*r^(1-γ)
  exact hα.trans ((mul_le_mul_of_nonneg_left hPow (by positivity)).trans_eq (by dsimp only [C]; ring))

end
end PersymmetricExtremals.Finite.CosineModel
