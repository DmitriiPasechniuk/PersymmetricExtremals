import PersymmetricExtremals.Chains.Sobolev.Hilbert

namespace PersymmetricExtremals.Chains.Sobolev

open Continuum MeasureTheory Real
open scoped InnerProductSpace
noncomputable section

/-- The continuous representative for the half-energy normalization of §2.1. -/
def packingRep (u : H1) (x : ℝ) : ℝ := sqrt 2 * H1.rep u x

def packingSlope (u : H1) (x : ℝ) : ℝ := sqrt 2 * H1.slope u x

private theorem regular_const_mul {f d : ℝ → ℝ} (h : SobolevRegular f d) (c : ℝ) :
    SobolevRegular (fun x => c * f x) (fun x => c * d x) := by
  refine ⟨h.value_memLp.const_mul c, h.derivative_memLp.const_mul c,
    fun a b => (h.locally_ac a b).const_mul c, ?_⟩
  filter_upwards [h.derivative_ae] with x hx
  exact hx.const_mul c

theorem packingRep_regular (u : H1) : SobolevRegular (packingRep u) (packingSlope u) :=
  regular_const_mul (H1.regular u) _

theorem packingRep_range_iff (f : ℝ → ℝ) :
    (∃ u : H1, packingRep u = f) ↔ ∃ d, SobolevRegular f d := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨packingSlope u, packingRep_regular u⟩
  · rintro ⟨d, h⟩
    obtain ⟨u, hu⟩ := (H1.range_iff (fun x => (sqrt 2)⁻¹ * f x)).mpr
      ⟨_, regular_const_mul h _⟩
    refine ⟨u, funext fun x => ?_⟩
    change sqrt 2 * H1.rep u x = _
    rw [congrFun hu x, ← mul_assoc, mul_inv_cancel₀ (sqrt_ne_zero'.mpr (by norm_num)), one_mul]

theorem packing_inner_energy (u v : H1) :
    inner ℝ u v =
      (1/2:ℝ) * ∫ x, packingSlope u x * packingSlope v x + packingRep u x * packingRep v x := by
  have he (x : ℝ) :
      packingSlope u x * packingSlope v x + packingRep u x * packingRep v x =
        2 * (H1.slope u x * H1.slope v x + H1.rep u x * H1.rep v x) := by
    unfold packingSlope packingRep
    have hs : (sqrt 2)^2 = 2 := sq_sqrt (by norm_num)
    linear_combination (H1.slope u x * H1.slope v x + H1.rep u x * H1.rep v x) * hs
  simp_rw [he]
  rw [integral_const_mul,
    integral_add (l2_product_integrable (H1.regular u).derivative_memLp (H1.regular v).derivative_memLp)
      (l2_product_integrable (H1.regular u).value_memLp (H1.regular v).value_memLp),
    H1.inner_energy]
  ring

theorem packing_norm_sq (u : H1) :
    ‖u‖^2 = (1/2:ℝ) * ∫ x, (packingSlope u x)^2 + (packingRep u x)^2 := by
  simpa only [real_inner_self_eq_norm_sq, pow_two] using packing_inner_energy u u

theorem packing_reproducing (z : ℝ) (u : H1) :
    inner ℝ (feature z) u = packingRep u z := by
  unfold packingRep H1.rep causalValue
  rw [← mul_assoc, mul_inv_cancel₀ (sqrt_ne_zero'.mpr (by norm_num)), one_mul]

theorem packing_kernel (x z : ℝ) :
    packingRep (feature z) x = exp (-|x-z|) := by
  rw [← packing_reproducing, feature_inner]

/-- The weak form of `(-∂² + 1) a_z / 2 = δ_z` on the real Sobolev space. -/
theorem packing_kernel_weak (z : ℝ) (u : H1) :
    (1/2:ℝ) * ∫ x,
      packingSlope (feature z) x * packingSlope u x + packingRep (feature z) x * packingRep u x =
      packingRep u z :=
  (packing_inner_energy (feature z) u).symm.trans (packing_reproducing z u)

end
end PersymmetricExtremals.Chains.Sobolev
