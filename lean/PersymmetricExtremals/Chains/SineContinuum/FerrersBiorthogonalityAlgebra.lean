import PersymmetricExtremals.Chains.SineContinuum.FerrersAngleModes

/-! Differentiated Wronskians for the real-angle biorthogonality calculation. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set

def angleBracket (f g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  f θ * deriv g θ - deriv f θ * g θ

private theorem angleCos_mem_cut {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : cos θ ∈ Ioo (-1:ℝ) 1 := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  constructor <;> nlinarith [sin_sq_add_cos_sq θ, sq_pos_of_pos hs]

theorem ferrersFirstAngle_differentiableAt (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    DifferentiableAt ℝ (ferrersFirstAngle n) θ := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hP := (legendre_derivative n (cos θ)).comp θ (hasDerivAt_cos θ)
  exact ((hasDerivAt_sin θ).sqrt hs.ne').differentiableAt.mul hP.differentiableAt

theorem ferrersSecondAngle_differentiableAt (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    DifferentiableAt ℝ (ferrersSecondAngle n) θ := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hQ := (ferrersLegendreQ_hasDerivAt n (angleCos_mem_cut hθ)).comp θ (hasDerivAt_cos θ)
  exact ((hasDerivAt_sin θ).sqrt hs.ne').differentiableAt.mul hQ.differentiableAt

private theorem angleBracket_deriv {f g : ℝ → ℝ} {θ a b : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ)
    (hf' : HasDerivAt (deriv f) (-a*f θ) θ)
    (hg' : HasDerivAt (deriv g) (-b*g θ) θ) :
    HasDerivAt (angleBracket f g) ((a-b)*f θ*g θ) θ := by
  have h : HasDerivAt (angleBracket f g) _ θ :=
    (hf.hasDerivAt.mul hg').sub (hf'.mul hg.hasDerivAt)
  exact h.congr_deriv (by ring)

theorem ferrersAngleBrackets_deriv (k n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    let A := ((k:ℝ)+1/2)^2 - ((n:ℝ)+1/2)^2
    HasDerivAt (angleBracket (ferrersFirstAngle k) (ferrersFirstAngle n))
      (A*ferrersFirstAngle k θ*ferrersFirstAngle n θ) θ ∧
    HasDerivAt (angleBracket (ferrersFirstAngle k) (ferrersSecondAngle n))
      (A*ferrersFirstAngle k θ*ferrersSecondAngle n θ) θ := by
  have h₁ := angleBracket_deriv (ferrersFirstAngle_differentiableAt k hθ)
    (ferrersFirstAngle_differentiableAt n hθ) (ferrersFirstAngle_second k hθ) (ferrersFirstAngle_second n hθ)
  have h₂ := angleBracket_deriv (ferrersFirstAngle_differentiableAt k hθ)
    (ferrersSecondAngle_differentiableAt n hθ) (ferrersFirstAngle_second k hθ) (ferrersSecondAngle_second n hθ)
  refine ⟨h₁.congr_deriv (by ring), h₂.congr_deriv (by ring)⟩

theorem ferrersAngleBracket_product_deriv (k n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    let y := ferrersFirstAngle k
    let p := ferrersFirstAngle n
    let q := ferrersSecondAngle n
    let A := ((k:ℝ)+1/2)^2 - ((n:ℝ)+1/2)^2
    HasDerivAt (fun t => angleBracket y p t*angleBracket y q t)
      (A*(y θ^2*deriv (fun t => p t*q t) θ - deriv (fun t => y t^2) θ*p θ*q θ)) θ := by
  obtain ⟨h₁,h₂⟩ := ferrersAngleBrackets_deriv k n hθ
  apply (h₁.mul h₂).congr_deriv
  have hpq : HasDerivAt (fun t => ferrersFirstAngle n t*ferrersSecondAngle n t) _ θ :=
    (ferrersFirstAngle_differentiableAt n hθ).hasDerivAt.mul
      (ferrersSecondAngle_differentiableAt n hθ).hasDerivAt
  have hy : HasDerivAt (fun t => ferrersFirstAngle k t^2) _ θ :=
    (ferrersFirstAngle_differentiableAt k hθ).hasDerivAt.pow 2
  rw [hpq.deriv,hy.deriv]
  simp only [angleBracket, Nat.cast_ofNat]
  ring

theorem ferrersAngle_diagonal_integrand (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) π) :
    let p := ferrersFirstAngle n
    let q := ferrersSecondAngle n
    p θ^2*deriv (fun t => p t*q t) θ =
      (1/2)*deriv (fun t => p t^3*q t) θ - (1/2)*p θ^2 := by
  have hp := (ferrersFirstAngle_differentiableAt n hθ).hasDerivAt
  have hq := (ferrersSecondAngle_differentiableAt n hθ).hasDerivAt
  dsimp only
  have hProd : HasDerivAt (fun t => ferrersFirstAngle n t*ferrersSecondAngle n t) _ θ := hp.mul hq
  have hCube : HasDerivAt (fun t => ferrersFirstAngle n t^3*ferrersSecondAngle n t) _ θ :=
    (hp.pow 3).mul hq
  rw [hProd.deriv,hCube.deriv]
  have hW := ferrersAngle_wronskian n hθ
  push_cast
  simp only [Pi.pow_apply]
  linear_combination (1/2:ℝ)*ferrersFirstAngle n θ^2*hW

end

end PersymmetricExtremals.Chains.SineContinuum
