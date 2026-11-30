import PersymmetricExtremals.Finite.Article
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

namespace PersymmetricExtremals

open Real Chains Set Filter
open scoped Topology
noncomputable section

/-- The infimum of the Green energies on the positive fibre. -/
def positiveFiberEnergyInf (β : ℝ) (hβ : -1 < β) (n : ℕ) : ℝ :=
  sInf (Set.range fun J : positiveFiber β hβ n => J.val.energy)

/-- The infimum of the Green energies on the nonnegative fibre. -/
def closedFiberEnergyInf (β : ℝ) (hβ : -1 < β) (n : ℕ) : ℝ :=
  sInf (Set.range fun J : closedFiber β hβ n => J.val.energy)

private theorem articleEnergy_nonneg {n : ℕ} (J : Chains.Jacobi n) : 0 ≤ J.energy :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (J.green i i))

theorem closedFiberEnergyInf_le_positive {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    closedFiberEnergyInf β hβ n ≤ positiveFiberEnergyInf β hβ n := by
  unfold closedFiberEnergyInf positiveFiberEnergyInf
  have hb : BddBelow (Set.range fun J : closedFiber β hβ n => J.val.energy) := by
    refine ⟨0,?_⟩
    rintro _ ⟨J,rfl⟩
    exact articleEnergy_nonneg J.val
  have hp : (Set.range fun J : positiveFiber β hβ n => J.val.energy).Nonempty := by
    obtain ⟨J⟩ := positiveFiber_nonempty hβ n
    exact ⟨J.val.energy,⟨J,rfl⟩⟩
  refine csInf_le_csInf hb hp ?_
  rintro _ ⟨J,rfl⟩
  exact ⟨⟨J.val,J.property.2⟩,rfl⟩

theorem positiveFiberEnergyInf_le_persymmetric {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    positiveFiberEnergyInf β hβ (n+1) ≤ (persymmetricJacobi β hβ n).val.energy := by
  unfold positiveFiberEnergyInf
  have hb : BddBelow (Set.range fun J : positiveFiber β hβ (n+1) => J.val.energy) := by
    refine ⟨0,?_⟩
    rintro _ ⟨J,rfl⟩
    exact articleEnergy_nonneg J.val
  exact csInf_le hb ⟨persymmetricJacobi β hβ n,rfl⟩

theorem le_closedFiberEnergyInf {β a : ℝ} (hβ : -1 < β) (n : ℕ)
    (ha : ∀ J : closedFiber β hβ n, a ≤ J.val.energy) :
    a ≤ closedFiberEnergyInf β hβ n := by
  unfold closedFiberEnergyInf
  have hn : (Set.range fun J : closedFiber β hβ n => J.val.energy).Nonempty := by
    obtain ⟨J⟩ := closedFiber_nonempty hβ n
    exact ⟨J.val.energy,⟨J,rfl⟩⟩
  refine le_csInf hn ?_
  rintro _ ⟨J,rfl⟩
  exact ha J

theorem closedFiber_trace_three_halves_error {β : ℝ} (hβ : -1 < β) {n : ℕ}
    (hn : 0 < n) (J : closedFiber β hβ n) :
    let N := shiftedSize β n
    let d := (β+1/2)/2
    0 ≤ N^3-(Matrix.trace J.val.green)^(3/2:ℝ) ∧
      N^3-(Matrix.trace J.val.green)^(3/2:ℝ) ≤ 3*d^2*N := by
  dsimp only
  let N := shiftedSize β n
  let T := Matrix.trace J.val.green
  let d := (β+1/2)/2
  let a := sqrt T
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hT : 0 ≤ T := by
    change 0 ≤ Matrix.trace J.val.green
    rw [closedFiber_trace hβ J]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith only [hn',hβ])
  have hN : 0 < N := by
    dsimp [N,shiftedSize]
    linarith only [hn',hβ]
  have hN₂ : N^2 = T+d^2 := by
    have hz := closedFiber_shiftedSize_sq hβ J
    change N^2 = T+(β+1/2)^2/4 at hz
    dsimp only [d]
    linarith only [hz,show ((β+1/2)/2)^2=(β+1/2)^2/4 by ring]
  have ha : 0 ≤ a := sqrt_nonneg _
  have ha₂ : a^2=T := sq_sqrt hT
  have hAN : a ≤ N := (sq_le_sq₀ ha hN.le).mp (by linarith only [ha₂,hN₂,sq_nonneg d])
  have he : T^(3/2:ℝ)=a^3 := by
    change T^(3/2:ℝ)=(sqrt T)^3
    rw [sqrt_eq_rpow,← rpow_mul_natCast hT]
    norm_num
  change 0 ≤ N^3-T^(3/2:ℝ) ∧ N^3-T^(3/2:ℝ) ≤ 3*d^2*N
  rw [he]
  constructor
  · exact sub_nonneg.mpr (pow_le_pow_left₀ ha hAN 3)
  have hF : N^2+N*a+a^2 ≤ 3*N^2 := by
    have ha₂' := pow_le_pow_left₀ ha hAN 2
    have hm := mul_le_mul_of_nonneg_left hAN hN.le
    nlinarith only [ha₂',hm]
  have H := mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr hAN)
  have H' : N^2*(N-a) ≤ N*(N^2-a^2) := by
    nlinarith only [mul_nonneg (mul_nonneg hN.le ha) (sub_nonneg.mpr hAN)]
  have hE : N*(N^2-a^2)=d^2*N := by
    rw [ha₂,hN₂]
    ring
  rw [hE] at H'
  nlinarith only [H,H']

theorem closedFiber_trace_normalized_lower {β A c : ℝ} (hβ : -1 < β) (hA : 0 ≤ A) (hc : 0 ≤ c)
    {n : ℕ} (hn : 0 < n) (J : closedFiber β hβ n) :
    let N := shiftedSize β n
    let d := (β+1/2)/2
    c*N^3*(1-(A+6*d^2)/(n:ℝ)) ≤
      c*(Matrix.trace J.val.green)^(3/2:ℝ)*(1-A/(n:ℝ)) := by
  dsimp only
  let N := shiftedSize β n
  let T := (Matrix.trace J.val.green)^(3/2:ℝ)
  let d := (β+1/2)/2
  let k := (n:ℝ)
  have hk : 0 < k := by dsimp only [k]; exact_mod_cast hn
  have hk' : 1 ≤ k := by dsimp only [k]; exact_mod_cast (show 1 ≤ n from hn)
  have hN : (3/4)*k ≤ N := by
    dsimp only [N,shiftedSize]
    linarith only [hβ,hk']
  have hNp : 0 ≤ N := (mul_nonneg (by norm_num) hk.le).trans hN
  obtain ⟨h₀,h₁⟩ := closedFiber_trace_three_halves_error hβ hn J
  have hT : T ≤ N^3 := sub_nonneg.mp h₀
  have hcmp : 3*k ≤ 6*N^2 := by
    have ht := pow_le_pow_left₀ (show 0 ≤ (3/4:ℝ)*k by positivity) hN 2
    have hu := mul_le_mul_of_nonneg_right hk' hk.le
    nlinarith only [ht,hu,hk]
  have h₁' : 3*d^2*N ≤ (6*d^2)*N^3/k := by
    apply (le_div_iff₀ hk).mpr
    have H := mul_le_mul_of_nonneg_left hcmp (mul_nonneg (sq_nonneg d) hNp)
    nlinarith only [H]
  have hErr : N^3-T ≤ (6*d^2)*N^3/k := h₁.trans h₁'
  have hA' := mul_le_mul_of_nonneg_left hT (div_nonneg hA hk.le)
  have hU : N^3-(6*d^2)*N^3/k ≤ T := by linarith only [hErr]
  have H : N^3*(1-(A+6*d^2)/k) ≤ T*(1-A/k) := by
    calc
      _ = (N^3-(6*d^2)*N^3/k)-(A/k)*N^3 := by ring
      _ ≤ T-(A/k)*T := sub_le_sub hU hA'
      _ = _ := by ring
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left H hc

theorem shiftedSize_div_size_tendsto (β : ℝ) :
    Tendsto (fun n : ℕ => shiftedSize β n/(n:ℝ)) atTop (𝓝 (1:ℝ)) := by
  let d := (β+1/2)/2
  have h₀ : Tendsto (fun n : ℕ => d*(1/(n:ℝ))) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul d
  have h₁ : Tendsto (fun n : ℕ => 1+d*(1/(n:ℝ))) atTop (𝓝 (1:ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add h₀
  apply h₁.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  change 1+d*(1/(n:ℝ))=((n:ℝ)+d)/(n:ℝ)
  field_simp [h]

end
end PersymmetricExtremals
