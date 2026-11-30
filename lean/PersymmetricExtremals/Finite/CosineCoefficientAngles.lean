import PersymmetricExtremals.Finite.CosineLogSine
import PersymmetricExtremals.Finite.CosineModel

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
noncomputable section

variable {γ d : ℝ}

/-- Sine arguments needed for a diagonal or link on the first half of the chain. -/
theorem coefficient_angle_sector (hγ : 0<γ) (hd : 0<d) :
    ∃ n₀ : ℕ, ∀ n≥n₀, ∀ m : ℕ, 1≤m → (m:ℝ)≤((n:ℝ)+1)/2+3 →
      ∀ s ∈ Icc (-1/2:ℝ) (γ+d+1),
        ((m:ℝ)/2)*step n γ d≤((m:ℝ)+s)*step n γ d ∧
        ((m:ℝ)+s)*step n γ d≤2*π/3 := by
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (30+2*(γ+d))
  refine ⟨n₀,?_⟩
  intro n hn m hm hM s hs
  have hn' : (n₀:ℝ)≤n := by exact_mod_cast hn
  have hm' : (1:ℝ)≤m := by exact_mod_cast hm
  have hstep : 0<step n γ d := step_pos hγ hd
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith only [hm',hs.1]) hstep.le
  · calc
      _ ≤ ((2/3)*size n γ d)*step n γ d := by
        apply mul_le_mul_of_nonneg_right _ hstep.le
        unfold size
        linarith only [hn₀,hn',hM,hs.2]
      _ = _ := by rw [mul_assoc,size_mul_step hγ hd]; ring

theorem log_sine_shift_linear (hγ : 0<γ) (hd : 0<d) :
    ∃ n₀ : ℕ, ∀ n≥n₀, ∀ m : ℕ, 1≤m → (m:ℝ)≤((n:ℝ)+1)/2+3 →
      let v := center γ d
      let h := step n γ d
      let t := ((m:ℝ)+v)*h
      ∀ s ∈ Icc (-1/2:ℝ) (γ+d+1),
        |log (sine n γ d ((m:ℝ)+s))-log (sine n γ d ((m:ℝ)+v))-
            (s-v)*h*(cos t/sin t)|≤(2*π*(γ+d+1))^2/(m:ℝ)^2 := by
  obtain ⟨n₀,hSector⟩ := coefficient_angle_sector hγ hd
  refine ⟨n₀,?_⟩
  intro n hn m hm hM
  dsimp only
  intro s hs
  let v := center γ d
  let h := step n γ d
  let a := ((m:ℝ)/2)*h
  let t := ((m:ℝ)+v)*h
  let x := ((m:ℝ)+s)*h
  have hstep : 0<h := step_pos hγ hd
  have hm' : 0<(m:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have ha : 0<a := by dsimp only [a]; positivity
  have hv : v∈Icc (-1/2:ℝ) (γ+d+1) := by
    dsimp [v,center]
    constructor <;> linarith only [hγ,hd]
  have hx : x∈Icc a (2*π/3) := hSector n hn m hm hM s hs
  have ht : t∈Icc a (2*π/3) := hSector n hn m hm hM v hv
  have hDiff : x-t=(s-v)*h := by dsimp only [x,t]; ring
  have hS : |s-v|≤γ+d+1 := by
    apply abs_le.mpr
    dsimp only [v,center]
    exact ⟨by linarith only [hs.1,hγ,hd],by linarith only [hs.2,hγ,hd]⟩
  have hS₂ : (s-v)^2≤(γ+d+1)^2 := by
    rw [← sq_abs (s-v)]
    exact pow_le_pow_left₀ (abs_nonneg _) hS 2
  have H := log_sine_linear_remainder ha hx ht
  rw [hDiff,mul_comm (cos t/sin t)] at H
  change |log (sin x)-log (sin t)-(s-v)*h*(cos t/sin t)|≤_
  calc
    _ ≤ (π/a)^2*((s-v)*h)^2 := H
    _ = (2*π)^2*(s-v)^2/(m:ℝ)^2 := by
      dsimp only [a]
      field_simp [hm'.ne',hstep.ne']
    _ ≤ (2*π)^2*(γ+d+1)^2/(m:ℝ)^2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS₂ (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

end
end PersymmetricExtremals.Finite.CosineModel
