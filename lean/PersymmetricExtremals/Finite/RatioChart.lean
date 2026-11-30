import PersymmetricExtremals.Finite.Article

namespace PersymmetricExtremals.Finite

open scoped BigOperators
noncomputable section

variable {n : ℕ}

/-- Centered log ratios against the final spectral weight. -/
def relativeLogWeights (S : Nodes (n + 1)) (w : WeightSimplex (n + 1)) (k : Fin n) : ℝ :=
  Real.log (w.val k.castSucc / w.val (Fin.last n)) -
    Real.log (S.persymmetricWeights.val k.castSucc / S.persymmetricWeights.val (Fin.last n))

def fromRelativeLogs (S : Nodes (n + 1)) (x : Fin n → ℝ) :
    Fiber (n + 1) S.polynomial :=
  logFiber S (Fin.lastCases 0 x)

theorem fromRelativeLogs_reverse (S : Nodes (n + 1)) (x : Fin n → ℝ) :
    reverseFiber (fromRelativeLogs S x) = fromRelativeLogs S (-x) := by
  rw [fromRelativeLogs, logFiber_reverse, fromRelativeLogs]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp
  · simp

theorem fromRelativeLogs_weights (S : Nodes (n + 1)) (x : Fin n → ℝ) :
    relativeLogWeights S (spectralWeights S (fromRelativeLogs S x)) = x := by
  funext k
  classical
  let v : Fin (n + 1) → ℝ := Fin.lastCases 0 x
  change relativeLogWeights S (spectralWeights S (reconstructFiber S (logWeights S v))) k = _
  rw [spectralWeights_reconstruct]
  unfold relativeLogWeights
  change Real.log
      ((Real.exp (v k.castSucc) * |S.polynomial.derivative.eval (S.value k.castSucc)|⁻¹ /
        logNormalizer S v) /
      (Real.exp (v (Fin.last n)) * |S.polynomial.derivative.eval (S.value (Fin.last n))|⁻¹ /
        logNormalizer S v)) - _ = _
  have hk := abs_pos.mpr (S.derivative_ne_zero k.castSucc)
  have hl := abs_pos.mpr (S.derivative_ne_zero (Fin.last n))
  have hpos := logNormalizer_pos S v
  have hps := S.derivativeNormalizer_pos
  simp only [Nodes.persymmetricWeights, v, Fin.lastCases_castSucc, Fin.lastCases_last,
    Real.exp_zero, one_mul]
  rw [div_div_div_cancel_right₀ hpos.ne', div_div_div_cancel_right₀ hps.ne',
    mul_div_assoc, Real.log_mul (Real.exp_pos _).ne' (div_ne_zero (inv_ne_zero hk.ne') (inv_ne_zero hl.ne')),
    Real.log_exp, add_sub_cancel_right]

theorem fromRelativeLogs_critical (S : Nodes (n + 1)) (hne : ∀ i, S.value i ≠ 1) :
    HasFDerivAt (𝕜 := ℝ) (fun x => (fromRelativeLogs S x).val.energy) 0 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := Fin.lastCases 0
      map_add' := fun _ _ => funext fun i => Fin.lastCases (by simp) (fun _ => by simp) i
      map_smul' := fun _ _ => funext fun i => Fin.lastCases (by simp) (fun _ => by simp) i }
  let D := L.toContinuousLinearMap
  have hD : D 0 = 0 := map_zero D
  have h := (logEnergy_analytic S hne (D 0)).differentiableAt.hasFDerivAt.comp 0 D.hasFDerivAt
  rw [hD, persymmetric_critical S hne, ContinuousLinearMap.zero_comp] at h
  exact h

end
end PersymmetricExtremals.Finite
