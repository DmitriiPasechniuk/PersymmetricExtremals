import PersymmetricExtremals.Chains.SineContinuum.FerrersWeightedProducts

/-! The real-angle biorthogonality integral (6.4). -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Real Set
open scoped Interval

private theorem ferrersFirstAngle_continuous (n : ℕ) : Continuous (ferrersFirstAngle n) := by
  have hP : Continuous (legendre n) := by
    unfold legendre
    exact (shifted n).continuous.comp (by fun_prop)
  change Continuous (fun θ => sqrt (sin θ)*legendre n (cos θ))
  exact (continuous_sqrt.comp continuous_sin).mul (hP.comp continuous_cos)

theorem ferrersAngle_biorthogonality (k n : ℕ) :
    (∫ θ in (0:ℝ)..π, ferrersFirstAngle k θ^2*
      deriv (fun t => ferrersFirstAngle n t*ferrersSecondAngle n t) θ) =
      if k=n then -(1/(2*(n:ℝ)+1)) else 0 := by
  let A (θ : ℝ) := ferrersFirstAngle k θ^2 * deriv (fun t => ferrersFirstAngle n t*ferrersSecondAngle n t) θ
  let B (θ : ℝ) := deriv (fun t => ferrersFirstAngle k t^2) θ * (ferrersFirstAngle n θ*ferrersSecondAngle n θ)
  let Y (θ : ℝ) := ferrersFirstAngle k θ^2*(ferrersFirstAngle n θ*ferrersSecondAngle n θ)
  have hA : IntervalIntegrable A volume 0 π := ferrersWeightedPair_integrable k n
  have hB : IntervalIntegrable B volume 0 π := ferrersWeightedPair_other_integrable k n
  have hY : ContinuousOn Y (Icc 0 π) :=
    ((ferrersFirstAngle_continuous k).pow 2).continuousOn.mul (ferrersAngle_pair_continuousOn n)
  have hY₀ : Y 0 = 0 := by
    have hz : (0:ℝ) ∈ Icc 0 π := ⟨le_rfl,pi_pos.le⟩
    dsimp only [Y]
    rw [ferrersFirstAngle_sq_formula k hz]
    simp
  have hYπ : Y π = 0 := by
    have hz : π ∈ Icc (0:ℝ) π := ⟨pi_pos.le,le_rfl⟩
    dsimp only [Y]
    rw [ferrersFirstAngle_sq_formula k hz]
    simp
  have hDer (θ : ℝ) (hθ : θ ∈ Ioo 0 π) : HasDerivAt Y (A θ+B θ) θ := by
    have h₁ := (ferrersAngle_first_sq_hasDerivAt k hθ).differentiableAt.hasDerivAt
    have h₂ := (ferrersAngle_pair_hasDerivAt n hθ).differentiableAt.hasDerivAt
    refine (show HasDerivAt Y _ θ from h₁.mul h₂).congr_deriv ?_
    dsimp only [A,B]
    ring
  have hYint : (∫ θ in (0:ℝ)..π, A θ + B θ) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le hY hDer (hA.add hB)
    simpa only [hYπ,hY₀,sub_zero] using h
  change (∫ θ in (0:ℝ)..π, A θ) = _
  by_cases h : k=n
  · subst k
    rw [ite_eq_left rfl]
    have hSq : IntervalIntegrable (fun θ => ferrersFirstAngle n θ^2) volume 0 π :=
      ((ferrersFirstAngle_continuous n).pow 2).intervalIntegrable 0 π
    have hEq : (∫ θ in (0:ℝ)..π, A θ) =
        ∫ θ in (0:ℝ)..π, (1/2)*(A θ+B θ)-(1/2)*ferrersFirstAngle n θ^2 := by
      apply intervalIntegral.integral_congr_uIoo
      rw [uIoo_of_le pi_pos.le]
      intro θ hθ
      have hYd : deriv (fun t => ferrersFirstAngle n t^3*ferrersSecondAngle n t) θ = A θ+B θ := by
        have he : (fun t => ferrersFirstAngle n t^3*ferrersSecondAngle n t) = Y := by
          ext t
          dsimp only [Y]
          ring
        rw [he,(hDer θ hθ).deriv]
      simpa only [A,hYd] using ferrersAngle_diagonal_integrand n hθ
    rw [intervalIntegral.integral_sub ((hA.add hB).const_mul _) (hSq.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hYint,ferrersAngle_first_sq_integral] at hEq
    rw [hEq]
    ring
  · rw [ite_eq_right h]
    let c : ℝ := ((k:ℝ)+1/2)^2-((n:ℝ)+1/2)^2
    have hc : c ≠ 0 := by
      apply sub_ne_zero.mpr
      rcases lt_or_gt_of_ne h with hk | hn
      · have H : (k:ℝ) < n := by exact_mod_cast hk
        exact ne_of_lt (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide : (2:ℕ)≠0))
      · have H : (n:ℝ) < k := by exact_mod_cast hn
        exact ne_of_gt (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide : (2:ℕ)≠0))
    have hD (θ : ℝ) (hθ : θ ∈ Ioo 0 π) :
        HasDerivAt (ferrersAngleBracketExtension k n) (c*(A θ-B θ)) θ := by
      apply (ferrersAngleBracketExtension_hasDerivAt k n hθ).congr_deriv
      dsimp only [A,B,c]
      ring
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le
      (ferrersAngleBracketExtension_continuous k n).continuousOn hD ((hA.sub hB).const_mul c)
    rw [ferrersAngleBracketExtension_zero,ferrersAngleBracketExtension_pi,sub_zero,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hA hB] at hI
    have hDiff := (mul_eq_zero.mp hI).resolve_left hc
    rw [intervalIntegral.integral_add hA hB] at hYint
    linarith only [hYint,hDiff]

end

end PersymmetricExtremals.Chains.SineContinuum
