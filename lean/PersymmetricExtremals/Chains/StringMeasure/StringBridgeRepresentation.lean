import PersymmetricExtremals.Chains.StringMeasure.StringBridgeEquivalence

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory Filter Set Module
open scoped Interval

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem packingBridgeEigenspaceEquiv_ae {a : ℝ} (ha : a ≠ 0)
    (hτ : stringLevel m hm a ≠ 0) (g : End.eigenspace m.kernel.toLinearMap a) :
    ((packingBridgeEigenspaceEquiv m hm hc ha hτ g : BridgeL2 (stringThetaUnit m hm hc))) =ᵐ[
      stringThetaUnit m hm hc] fun s =>
        stringQuantilePrimitive m hm hc (stringEigenRep m hm hc g) s / bridgeWeight s := by
  let hK : m.kernel g = a • (g:m.space) := End.mem_eigenspace_iff.mp g.property
  exact (freeString_bridge_eigen_eq m hm hc hτ (kernelEigen_freeStringMode m hm hc ha hK)).choose_spec.1

theorem stringQuantilePrimitive_constant_one :
    stringQuantilePrimitive m hm hc (fun _ => 1) 1 = 1 := by
  rw [stringQuantilePrimitive_at_one m hm hc]
  simp

theorem freeString_constant_left {τ : ℝ} {f : ℝ → ℝ} (hf : FreeStringMode m hm hc τ f)
    {x y : ℝ} (hx : ∀ z < x, stringDensity m hm hc z = 0) (hy : y ≤ x) :
    f y = f x := by
  have hD (z : ℝ) (hz : z ∈ uIcc y x) : HasDerivAt f 0 z := by
    rw [uIcc_of_le hy] at hz
    have hr := (freeString_free_slopes m hm hc hf z).1 (fun t ht => hx t (ht.trans_le hz.2))
    simpa only [hr] using (hf.differentiable z).hasDerivAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hD (intervalIntegrable_const (c := (0:ℝ)))
  rw [intervalIntegral.integral_zero] at he
  exact (sub_eq_zero.mp he.symm).symm

theorem freeString_constant_right {τ : ℝ} {f : ℝ → ℝ} (hf : FreeStringMode m hm hc τ f)
    {x y : ℝ} (hx : ∀ z > x, stringDensity m hm hc z = 0) (hy : x ≤ y) :
    f y = f x := by
  have hD (z : ℝ) (hz : z ∈ uIcc x y) : HasDerivAt f 0 z := by
    rw [uIcc_of_le hy] at hz
    have hr := (freeString_free_slopes m hm hc hf z).2 (fun t ht => hx t (hz.1.trans_lt ht))
    simpa only [hr] using (hf.differentiable z).hasDerivAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hD (intervalIntegrable_const (c := (0:ℝ)))
  rw [intervalIntegral.integral_zero] at he
  exact sub_eq_zero.mp he.symm

end
end PersymmetricExtremals.Chains.StringMeasure
