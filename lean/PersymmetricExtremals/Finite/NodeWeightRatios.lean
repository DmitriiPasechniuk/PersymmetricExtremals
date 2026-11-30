import PersymmetricExtremals.Finite.Persymmetric

namespace PersymmetricExtremals.Finite

open Polynomial
noncomputable section

variable {n : ℕ}

/-- Absolute Vandermonde denominator at one of the nodes. -/
def Nodes.gapProduct (S : Nodes (n+1)) (i : Fin (n+1)) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, |S.value i-S.value j|

theorem Nodes.gapProduct_eq_derivative (S : Nodes (n+1)) (i : Fin (n+1)) :
    S.gapProduct i = |S.polynomial.derivative.eval (S.value i)| := by
  unfold Nodes.gapProduct Nodes.polynomial
  rw [← Finset.mul_prod_erase Finset.univ (fun j => X-C (S.value j))
    (Finset.mem_univ i)]
  rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.derivative_X_sub_C]
  simp only [Polynomial.eval_one, one_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_prod]
  rw [Finset.abs_prod]

theorem Nodes.gapProduct_pos (S : Nodes (n+1)) (i : Fin (n+1)) :
    0 < S.gapProduct i := by
  rw [S.gapProduct_eq_derivative]
  exact abs_pos.mpr (S.derivative_ne_zero i)

/-- Product of the individual comparison-to-target spectral gap ratios. -/
def Nodes.gapRatio (S₀ S : Nodes (n+1)) (i : Fin (n+1)) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, |S₀.value i-S₀.value j| /|S.value i-S.value j|

theorem Nodes.gapRatio_eq (S₀ S : Nodes (n+1)) (i : Fin (n+1)) :
    S₀.gapRatio S i = S₀.gapProduct i/S.gapProduct i := by
  unfold Nodes.gapRatio Nodes.gapProduct
  rw [Finset.prod_div_distrib]

def Nodes.reweightedGap (S₀ S : Nodes (n+1)) (i : Fin (n+1)) : ℝ :=
  S₀.persymmetricWeights.val i*S₀.gapRatio S i

theorem Nodes.reweightedGap_eq (S₀ S : Nodes (n+1)) (i : Fin (n+1)) :
    S₀.reweightedGap S i = (S.gapProduct i)⁻¹/S₀.derivativeNormalizer := by
  unfold Nodes.reweightedGap
  rw [S₀.gapRatio_eq]
  change |S₀.polynomial.derivative.eval (S₀.value i)|⁻¹/S₀.derivativeNormalizer *
    (S₀.gapProduct i/S.gapProduct i) = _
  rw [← S₀.gapProduct_eq_derivative]
  field_simp [(S₀.gapProduct_pos i).ne', (S.gapProduct_pos i).ne',
    S₀.derivativeNormalizer_pos.ne']

theorem Nodes.reweightedGap_sum (S₀ S : Nodes (n+1)) :
    (∑ i, S₀.reweightedGap S i) = S.derivativeNormalizer/S₀.derivativeNormalizer := by
  simp_rw [S₀.reweightedGap_eq, S.gapProduct_eq_derivative]
  rw [← Finset.sum_div]
  rfl

theorem Nodes.persymmetricWeights_gapRatio (S₀ S : Nodes (n+1)) (i : Fin (n+1)) :
    S.persymmetricWeights.val i =
      (∑ j, S₀.reweightedGap S j)⁻¹*S₀.reweightedGap S i := by
  rw [S₀.reweightedGap_sum, S₀.reweightedGap_eq, S.gapProduct_eq_derivative]
  change |S.polynomial.derivative.eval (S.value i)|⁻¹/S.derivativeNormalizer = _
  field_simp [S.derivativeNormalizer_pos.ne', S₀.derivativeNormalizer_pos.ne']

end
end PersymmetricExtremals.Finite
