import PersymmetricExtremals.Chains.SineContinuum.AxisMode

namespace PersymmetricExtremals.Chains.SineContinuum

open Filter Real Set
open scoped Topology

noncomputable section

/-- Euler differentiation in the hypergeometric variable. -/
def parameterEuler (f : ℝ → ℝ) (p : ℝ) : ℝ := p * deriv f p

/-- Euler differentiation transported to the imaginary-axis coordinate. -/
def axisEuler (f : ℝ → ℝ) (u : ℝ) : ℝ := sinh u / 2 * deriv f u

private theorem parameterEuler_hasDerivAt {f : ℝ → ℝ} {p : ℝ}
    (hf : DifferentiableAt ℝ (deriv f) p) :
    HasDerivAt (parameterEuler f) (deriv f p + p * deriv (deriv f) p) p := by
  have h : HasDerivAt (parameterEuler f) _ p := (hasDerivAt_id p).mul hf.hasDerivAt
  simpa only [id_eq, one_mul] using h

theorem parameterEuler_iterated {f : ℝ → ℝ} {p : ℝ} (hf : DifferentiableAt ℝ (deriv f) p) :
    parameterEuler (parameterEuler f) p = p * deriv f p + p^2 * deriv (deriv f) p := by
  rw [parameterEuler, (parameterEuler_hasDerivAt hf).deriv]
  ring

theorem parameterEuler_pullback {f : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hf : DifferentiableAt ℝ f (axisLambda u)) :
    parameterEuler f (axisLambda u) = axisEuler (fun x => f (axisLambda x)) u := by
  have h : HasDerivAt (fun x => f (axisLambda x)) _ u :=
    hf.hasDerivAt.comp u (axisLambda_hasDerivAt hu)
  rw [parameterEuler, axisEuler, h.deriv]
  field_simp [(sinh_pos_iff.mpr hu).ne']

theorem axisEuler_iterated {f : ℝ → ℝ} {u : ℝ} (hf : DifferentiableAt ℝ (deriv f) u) :
    axisEuler (axisEuler f) u =
      sinh u ^ 2 / 4 * deriv (deriv f) u + sinh u * cosh u / 4 * deriv f u := by
  have h : HasDerivAt (axisEuler f) _ u :=
    ((hasDerivAt_sinh u).div_const 2).mul hf.hasDerivAt
  rw [axisEuler, h.deriv]
  ring

theorem parameterEuler_pullback_iterated {f : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hf : ∀ p ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f p)
    (hf' : DifferentiableAt ℝ (deriv f) (axisLambda u)) :
    parameterEuler (parameterEuler f) (axisLambda u) =
      axisEuler (axisEuler (fun x => f (axisLambda x))) u := by
  have E : (fun x => parameterEuler f (axisLambda x)) =ᶠ[𝓝 u]
      axisEuler (fun x => f (axisLambda x)) :=
    (show ∀ᶠ x in 𝓝 u, 0 < x from Ioi_mem_nhds hu).mono
      (fun x hx => parameterEuler_pullback hx (hf _ (axisLambda_mem hx)))
  rw [parameterEuler_pullback hu (parameterEuler_hasDerivAt hf').differentiableAt,
    axisEuler, E.deriv_eq]
  rfl

theorem solution_euler_equation (G : HypergeometricSolution) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    parameterEuler (parameterEuler G.value) p =
      p * (parameterEuler (parameterEuler G.value) p + parameterEuler G.value p + G.value p / 4) := by
  have E : deriv G.value =ᶠ[𝓝 p] G.firstDerivative :=
    (show ∀ᶠ x in 𝓝 p, x ∈ Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds hp).mono
      (fun x hx => (G.hasDerivAt_value x hx).deriv)
  have h := (G.hasDerivAt_first p hp).congr_of_eventuallyEq E
  rw [parameterEuler_iterated h.differentiableAt, parameterEuler,
    (G.hasDerivAt_value p hp).deriv, h.deriv]
  linear_combination p * G.equation p hp

theorem parameterEuler_conjugation {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : DifferentiableAt ℝ f p) :
    parameterEuler (fun x => x ^ (1/4 : ℝ) * f x) p =
      p ^ (1/4 : ℝ) * (parameterEuler f p + (1/4 : ℝ) * f p) := by
  have h : HasDerivAt (fun x => x ^ (1/4 : ℝ) * f x) _ p :=
    (hasDerivAt_rpow_const (p := (1/4 : ℝ)) (Or.inl hp.ne')).mul hf.hasDerivAt
  rw [parameterEuler, h.deriv, parameterEuler]
  have hp' : p ^ ((1/4 : ℝ) - 1) * p = p ^ (1/4 : ℝ) := by
    rw [← rpow_add_one hp.ne' ((1/4 : ℝ)-1), sub_add_cancel]
  linear_combination (f p / 4) * hp'

/-- The zero mode regarded as a function of the hypergeometric variable. -/
def parameterMode (G : HypergeometricSolution) (p : ℝ) : ℝ :=
  sqrt 2 * p ^ (1/4 : ℝ) * G.value p

private theorem parameterWeight_hasDerivAt {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun x : ℝ => sqrt 2 * x ^ (1/4 : ℝ))
      (sqrt 2 * p ^ (1/4 : ℝ) / (4*p)) p := by
  have h := (hasDerivAt_rpow_const (p := (1/4 : ℝ)) (Or.inl hp.ne')).const_mul (sqrt 2)
  convert h using 1
  have hx : p ^ ((1/4 : ℝ) - 1) * p = p ^ (1/4 : ℝ) := by
    rw [← rpow_add_one hp.ne' ((1/4 : ℝ)-1), sub_add_cancel]
  rw [(eq_div_iff hp.ne').mpr hx]
  ring

private theorem parameterMode_elaborated_deriv (G : HypergeometricSolution) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (parameterMode G)
      (sqrt 2 * p ^ (1/4 : ℝ) * (G.firstDerivative p + G.value p / (4*p))) p := by
  have h : HasDerivAt (parameterMode G) _ p :=
    (parameterWeight_hasDerivAt hp.1).mul (G.hasDerivAt_value p hp)
  convert h using 1
  ring

private theorem parameterMode_elaborated_deriv₂ (G : HypergeometricSolution) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (parameterMode G))
      (sqrt 2 * p ^ (1/4 : ℝ) * (G.secondDerivative p + G.firstDerivative p / (2*p) -
        3 * G.value p / (16*p^2))) p := by
  have H := (parameterWeight_hasDerivAt hp.1).mul ((G.hasDerivAt_first p hp).add
    ((G.hasDerivAt_value p hp).div ((hasDerivAt_id p).const_mul 4)
      (mul_ne_zero (by norm_num) hp.1.ne')))
  have E : deriv (parameterMode G) =ᶠ[𝓝 p] fun x =>
      sqrt 2 * x ^ (1/4 : ℝ) * (G.firstDerivative x + G.value x / (4*x)) :=
    (show ∀ᶠ x in 𝓝 p, x ∈ Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds hp).mono
      (fun _ hx => (parameterMode_elaborated_deriv G hx).deriv)
  convert H.congr_of_eventuallyEq E using 1
  simp only [Pi.add_apply, Pi.div_apply, id_eq]
  field_simp [hp.1.ne']
  ring

theorem parameterMode_euler_equations (G : HypergeometricSolution) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let ψ := parameterMode G
    let D := parameterEuler ψ p
    let DD := parameterEuler (parameterEuler ψ) p
    DD - D/2 + ψ p/16 = p*(DD + D/2 + ψ p/16) ∧
    (1-p)*(DD + ψ p/16) = (1+p)/2*D := by
  intro ψ D DD
  let A := sqrt 2 * p ^ (1/4 : ℝ)
  have hd : D = A * (p * G.firstDerivative p + G.value p/4) := by
    dsimp only [D, ψ]
    rw [parameterEuler, (parameterMode_elaborated_deriv G hp).deriv]
    change p * (A * (G.firstDerivative p + G.value p/(4*p))) = _
    field_simp [hp.1.ne']
  have hdd : DD = A * (p^2 * G.secondDerivative p + (3/2)*p*G.firstDerivative p + G.value p/16) := by
    dsimp only [DD, ψ]
    rw [parameterEuler_iterated (parameterMode_elaborated_deriv₂ G hp).differentiableAt,
      (parameterMode_elaborated_deriv G hp).deriv, (parameterMode_elaborated_deriv₂ G hp).deriv]
    change p * (A * (G.firstDerivative p + G.value p/(4*p))) +
      p^2 * (A * (G.secondDerivative p + G.firstDerivative p/(2*p) - 3*G.value p/(16*p^2))) = _
    field_simp [hp.1.ne']
    ring
  have H : DD - D/2 + ψ p/16 = p*(DD + D/2 + ψ p/16) := by
    rw [hd, hdd, show ψ p = A * G.value p from rfl]
    linear_combination (A*p) * G.equation p hp
  exact ⟨H, by linear_combination H⟩

theorem axisMode_scaled_equation (G : HypergeometricSolution) {u : ℝ} (hu : 0 < u) :
    sinh u ^ 2 / 4 * deriv (deriv (axisMode G)) u + axisMode G u/16 = 0 := by
  let p := axisLambda u
  have hp := axisLambda_mem hu
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :=
    (parameterMode_elaborated_deriv G hx).differentiableAt
  have hx := (axisMode_hasDerivAt_deriv G hu).differentiableAt
  have h := (parameterMode_euler_equations G hp).2
  change (1-p)*(parameterEuler (parameterEuler (parameterMode G)) p + axisMode G u/16) =
    (1+p)/2*parameterEuler (parameterMode G) p at h
  rw [parameterEuler_pullback_iterated hu hd (parameterMode_elaborated_deriv₂ G hp).differentiableAt,
    parameterEuler_pullback hu (hd p hp)] at h
  change (1-p)*(axisEuler (axisEuler (axisMode G)) u + axisMode G u/16) =
    (1+p)/2*axisEuler (axisMode G) u at h
  rw [axisEuler_iterated hx, axisEuler] at h
  have hc : (1-p)*cosh u = 1+p := by
    rw [(axisLambda_hyperbolic hu).2.2]
    change (1-p)*((1+p)/(1-p)) = _
    exact mul_div_cancel₀ (1 + p) (sub_pos.mpr hp.2).ne'
  apply (mul_eq_zero.mp _).resolve_left (sub_pos.mpr hp.2).ne'
  linear_combination h - sinh u/4 * deriv (axisMode G) u * hc

end
end PersymmetricExtremals.Chains.SineContinuum
