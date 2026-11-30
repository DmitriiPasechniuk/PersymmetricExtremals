import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalModeOperator
import PersymmetricExtremals.Chains.SineContinuum.ProfileAbelObjects

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter Polynomial
open scoped Topology

noncomputable section

/-- The two Wronskian factors of one Legendre mode. -/
def spatialNormalWronskian (F : ℝ → ℝ) (j : ℕ) (p : ℝ) : ℝ :=
  F p*deriv (legendreValue j) p-deriv F p*legendreValue j p

/-- The single-mode input to the normal integral operator. -/
def spatialNormalModeInput (j : ℕ) (p : ℝ) : ℝ :=
  let a := hypergeometricF p*spatialNormalF₂ p
  profileFrequency j^2*(legendreValue j p)^2/a-
    spatialWeight p^2*spatialNormalWronskian hypergeometricF j p*
      spatialNormalWronskian spatialNormalF₂ j p/a^2

theorem spatialNormal_legendreFlux_hasDerivAt (j : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => spatialWeight s^2*deriv (legendreValue j) s)
      ((1/4-profileFrequency j^2)*legendreValue j p) p := by
  let A : Polynomial ℝ := (X-X^2)*(shifted j).derivative
  have hA := (A.hasDerivAt p).congr_deriv
    (show A.derivative.eval p = (1/4-profileFrequency j^2)*legendreValue j p by
    change (((X-X^2)*(shifted j).derivative).derivative).eval p = _
    rw [eq_neg_of_add_eq_zero_left (shifted_sturm j)]
    simp only [eval_neg,eval_mul,eval_C,legendreValue,profileFrequency]
    ring)
  refine hA.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hp) fun s hs => ?_)
  have hw : spatialWeight s^2=s*(1-s) := sq_sqrt (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))
  change spatialWeight s^2*deriv (legendreValue j) s = A.eval s
  have hD : HasDerivAt (legendreValue j) ((shifted j).derivative.eval s) s := (shifted j).hasDerivAt s
  rw [hD.deriv,hw]
  simp only [A,eval_mul,eval_sub,eval_X,eval_pow]
  ring

private theorem spatialNormal_weightedWronskian_of_flux (j : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1)
    (F : ℝ → ℝ) (hF : HasDerivAt F (deriv F p) p)
    (hFlux : HasDerivAt (fun q => spatialWeight q^2*deriv F q) (F p/4) p) :
    HasDerivAt (fun q => spatialWeight q^2*spatialNormalWronskian F j q)
      (-(profileFrequency j)^2*F p*legendreValue j p) p := by
  have hL : HasDerivAt (legendreValue j) (deriv (legendreValue j) p) p := by
    have hD : HasDerivAt (legendreValue j) ((shifted j).derivative.eval p) p := (shifted j).hasDerivAt p
    rwa [hD.deriv]
  have h := (hF.mul (spatialNormal_legendreFlux_hasDerivAt j hp)).sub (hFlux.mul hL)
  convert h using 1
  · funext q
    simp only [spatialNormalWronskian,Pi.sub_apply,Pi.mul_apply]
    ring
  · ring

theorem spatialNormal_weightedWronskian_derivatives (j : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun q => spatialWeight q^2*spatialNormalWronskian hypergeometricF j q)
      (-(profileFrequency j)^2*hypergeometricF p*legendreValue j p) p ∧
    HasDerivAt (fun q => spatialWeight q^2*spatialNormalWronskian spatialNormalF₂ j q)
      (-(profileFrequency j)^2*spatialNormalF₂ p*legendreValue j p) p := by
  have h₁ := spatialNormalF₁_hasDerivAt hp
  have h₂ := spatialNormalF₂_hasDerivAt hp
  exact ⟨spatialNormal_weightedWronskian_of_flux j hp hypergeometricF
    (by rwa [h₁.deriv]) (spatialHypergeometric_divergence hp).1,
    spatialNormal_weightedWronskian_of_flux j hp spatialNormalF₂
      (by rwa [h₂.deriv]) (spatialHypergeometric_divergence hp).2⟩

private theorem spatialNormal_quotient_of_derivative (j : ℕ) {p : ℝ}
    (F : ℝ → ℝ) (hF : HasDerivAt F (deriv F p) p) (hF₀ : F p≠0) :
    HasDerivAt (fun q => legendreValue j q/F q) (spatialNormalWronskian F j p/(F p)^2) p := by
  have hD : HasDerivAt (legendreValue j) ((shifted j).derivative.eval p) p := (shifted j).hasDerivAt p
  have hL : HasDerivAt (legendreValue j) (deriv (legendreValue j) p) p := by rwa [hD.deriv]
  apply (hL.div hF hF₀).congr_deriv
  unfold spatialNormalWronskian
  ring

theorem spatialNormal_mode_quotient_derivatives (j : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun q => legendreValue j q/hypergeometricF q)
      (spatialNormalWronskian hypergeometricF j p/(hypergeometricF p)^2) p ∧
    HasDerivAt (fun q => legendreValue j q/spatialNormalF₂ q)
      (spatialNormalWronskian spatialNormalF₂ j p/(spatialNormalF₂ p)^2) p := by
  have h₁ := spatialNormalF₁_hasDerivAt hp
  have h₂ := spatialNormalF₂_hasDerivAt hp
  have hpos := spatialNormal_hypergeometric_ge_one hp
  exact ⟨spatialNormal_quotient_of_derivative j hypergeometricF (by rwa [h₁.deriv]) (by linarith [hpos.1]),
    spatialNormal_quotient_of_derivative j spatialNormalF₂ (by rwa [h₂.deriv]) (by linarith [hpos.2])⟩

/-- Differentiated normal primitives for a fixed Legendre mode. -/
theorem spatialNormal_mode_primitive_derivatives (j : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    let F₁ := hypergeometricF
    let F₂ := spatialNormalF₂
    let L := legendreValue j
    let W₁ := spatialNormalWronskian F₁ j
    let W₂ := spatialNormalWronskian F₂ j
    HasDerivAt (fun q => spatialWeight q^2*L q*W₁ q/F₂ q) (-spatialNormalModeInput j p*(F₁ p)^2) p ∧
    HasDerivAt (fun q => spatialWeight q^2*L q*W₂ q/F₁ q) (-spatialNormalModeInput j p*(F₂ p)^2) p ∧
    HasDerivAt (fun q => spatialWeight q^4*W₁ q*W₂ q)
      (-(profileFrequency j)^2*spatialWeight p^2*L p*(F₁ p*W₂ p+F₂ p*W₁ p)) p := by
  dsimp only
  have hW := spatialNormal_weightedWronskian_derivatives j hp
  have hQ := spatialNormal_mode_quotient_derivatives j hp
  have hpos := spatialNormal_hypergeometric_ge_one hp
  have h₁ : hypergeometricF p≠0 := by linarith [hpos.1]
  have h₂ : spatialNormalF₂ p≠0 := by linarith [hpos.2]
  refine ⟨?_,?_,?_⟩
  · convert hW.1.mul hQ.2 using 1
    · funext q
      simp only [Pi.mul_apply]
      ring
    · unfold spatialNormalModeInput
      field_simp [h₁,h₂]
      ring
  · convert hW.2.mul hQ.1 using 1
    · funext q
      simp only [Pi.mul_apply]
      ring
    · unfold spatialNormalModeInput
      field_simp [h₁,h₂]
      ring
  · convert hW.1.mul hW.2 using 1
    · funext q
      simp only [Pi.mul_apply]
      ring
    · ring

/-- Re-express the product derivative using the square of the Legendre mode. -/
theorem spatialNormal_mode_product_derivative (j : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    let L := legendreValue j
    let F₁ := hypergeometricF
    let F₂ := spatialNormalF₂
    let W₁ := spatialNormalWronskian F₁ j
    let W₂ := spatialNormalWronskian F₂ j
    L p*(F₁ p*W₂ p+F₂ p*W₁ p) =
      (F₁ p*F₂ p)^2*deriv (fun q => (L q)^2/(F₁ q*F₂ q)) p := by
  dsimp only
  have hpos := spatialNormal_hypergeometric_ge_one hp
  have h₁ : hypergeometricF p≠0 := by linarith [hpos.1]
  have h₂ : spatialNormalF₂ p≠0 := by linarith [hpos.2]
  have hF := spatialNormalF₁_hasDerivAt hp
  have hG := spatialNormalF₂_hasDerivAt hp
  have hP : HasDerivAt (legendreValue j) ((shifted j).derivative.eval p) p := (shifted j).hasDerivAt p
  have h : HasDerivAt (fun q => (legendreValue j q)^2/(hypergeometricF q*spatialNormalF₂ q)) _ p :=
    (hP.pow 2).div (hF.mul hG) (mul_ne_zero h₁ h₂)
  rw [h.deriv]
  unfold spatialNormalWronskian
  rw [hP.deriv,hF.deriv,hG.deriv]
  simp only [Pi.pow_apply]
  field_simp [h₁,h₂]
  ring

/-- The algebraic identity used to reduce the integrated mode expression. -/
theorem spatialNormal_mode_algebra (j : ℕ) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    let L := legendreValue j
    let F₁ := hypergeometricF
    let F₂ := spatialNormalF₂
    let W₁ := spatialNormalWronskian F₁ j
    let W₂ := spatialNormalWronskian F₂ j
    let D := deriv (fun q => F₁ q*F₂ q)
    (deriv F₁ p)^2*F₂ p*W₂ p-(deriv F₂ p)^2*F₁ p*W₁ p =
      (deriv F₁ p*F₂ p-F₁ p*deriv F₂ p)*
        (deriv L p*D p-L p*deriv F₁ p*deriv F₂ p) := by
  dsimp only
  have hF := spatialNormalF₁_hasDerivAt hp
  have hG := spatialNormalF₂_hasDerivAt hp
  have h : HasDerivAt (fun q => hypergeometricF q*spatialNormalF₂ q) _ p := hF.mul hG
  rw [h.deriv,← hF.deriv,← hG.deriv]
  unfold spatialNormalWronskian
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
