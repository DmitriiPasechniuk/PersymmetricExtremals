import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalSingleMode
import PersymmetricExtremals.Chains.SineContinuum.LegendreSymmetry

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Polynomial

noncomputable section

private theorem spatialNormal_legendre_reflect (j : ℕ) (p : ℝ) :
    legendreValue j (1-p)=(-1:ℝ)^j*legendreValue j p ∧
    deriv (legendreValue j) (1-p)=-(-1:ℝ)^j*deriv (legendreValue j) p := by
  have he (q : ℝ) : legendreValue j (1-q)=(-1:ℝ)^j*legendreValue j q := shifted_reflect j q
  have h₁ : HasDerivAt (legendreValue j) ((shifted j).derivative.eval (1-p)) (1-p) :=
    (shifted j).hasDerivAt (1-p)
  have h₂ : HasDerivAt (legendreValue j) ((shifted j).derivative.eval p) p := (shifted j).hasDerivAt p
  have hm := h₁.comp p ((hasDerivAt_id p).const_sub 1)
  rw [show legendreValue j ∘ (fun q : ℝ => 1-q)=(fun q => (-1:ℝ)^j*legendreValue j q) from funext he] at hm
  have hd := hm.unique (h₂.const_mul ((-1:ℝ)^j))
  refine ⟨he p,?_⟩
  rw [h₁.deriv,h₂.deriv]
  linear_combination -hd

private theorem spatialNormal_mode_wronskians_reflect (j : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    spatialNormalWronskian hypergeometricF j (1-p)=
      -(-1:ℝ)^j*spatialNormalWronskian spatialNormalF₂ j p ∧
    spatialNormalWronskian spatialNormalF₂ j (1-p)=
      -(-1:ℝ)^j*spatialNormalWronskian hypergeometricF j p := by
  have h := spatialNormal_legendre_reflect j p
  have hR : spatialNormalF₂ (1-p)=hypergeometricF p := by unfold spatialNormalF₂; rw [sub_sub_cancel]
  have hd := (spatialNormalF₂_hasDerivAt (reflect_mem hp)).deriv
  rw [sub_sub_cancel] at hd
  constructor
  · unfold spatialNormalWronskian
    rw [h.1,h.2,show hypergeometricF (1-p)=spatialNormalF₂ p from rfl,(spatialNormalF₂_hasDerivAt hp).deriv]
    ring
  · unfold spatialNormalWronskian
    rw [h.1,h.2,hR,hd]
    ring

/-- The weighted Wronskian product is symmetric in the parameter interval. -/
theorem spatialNormal_mode_wronskian_product_reflect (j : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    spatialWeight (1-p)^4*spatialNormalWronskian hypergeometricF j (1-p)*
      spatialNormalWronskian spatialNormalF₂ j (1-p) =
    spatialWeight p^4*spatialNormalWronskian hypergeometricF j p*spatialNormalWronskian spatialNormalF₂ j p := by
  have h := spatialNormal_mode_wronskians_reflect j hp
  rw [spatialWeight_reflect,h.1,h.2]
  have hE : ((-1:ℝ)^j)^2=1 := by
    rw [← pow_mul,Nat.mul_comm j 2,pow_mul]
    norm_num
  calc
    _ = ((-1:ℝ)^j)^2*(spatialWeight p^4*spatialNormalWronskian hypergeometricF j p*
        spatialNormalWronskian spatialNormalF₂ j p) := by ring
    _ = _ := by rw [hE,one_mul]

end
end PersymmetricExtremals.Chains.SineContinuum
