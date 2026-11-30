import PersymmetricExtremals.Chains.SineContinuum.AxisKernelNome
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set Filter
open scoped Topology

private theorem differentiableAt_of_nome_pullback {f g : ℝ → ℝ} {u d : ℝ}
    (hf : HasStrictDerivAt f d u) (hd : d ≠ 0)
    (hg : DifferentiableAt ℝ (g ∘ f) u) : DifferentiableAt ℝ g (f u) := by
  let v := hf.localInverse f d u hd
  have hv : DifferentiableAt ℝ v (f u) := (hf.to_localInverse hd).hasDerivAt.differentiableAt
  have hleft : (fun x => v (f x)) =ᶠ[𝓝 u] id := hf.eventually_left_inverse hd
  have hvalue : v (f u) = u := hleft.eq_of_nhds
  have hg' : DifferentiableAt ℝ (g ∘ f) (v (f u)) := by rw [hvalue]; exact hg
  have heq : g =ᶠ[𝓝 (f u)] (g ∘ f) ∘ v :=
    (hf.eventually_right_inverse hd).mono fun x hx => (congrArg g hx).symm
  exact (hg'.comp (f u) hv).congr_of_eventuallyEq heq

private theorem axisNome_strictDeriv {u : ℝ} (hu : 0 < u) :
    HasStrictDerivAt axisNome (2 / axisAOne u * axisNome u) u := by
  have ha := ((axisSquare_differentiable₃ axisPsiOne_secondOrder) u hu).1.continuousAt
  have hq := (axisNome_hasDerivAt hu).continuousAt
  have h₂ : ContinuousAt (fun _ : ℝ => (2 : ℝ)) u := continuousAt_const
  exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    ((show ∀ᶠ t in 𝓝 u, 0 < t from Ioi_mem_nhds hu).mono fun _ hx => axisNome_hasDerivAt hx)
    ((h₂.div ha (axisA_pos hu).1.ne').mul hq)

private theorem axisComplementNome_strictDeriv {u : ℝ} (hu : 0 < u) :
    HasStrictDerivAt axisComplementNome (-2 / axisATwo u * axisComplementNome u) u := by
  have ha := ((axisSquare_differentiable₃ axisPsiTwo_secondOrder) u hu).1.continuousAt
  have hq := (axisComplementNome_hasDerivAt hu).continuousAt
  have h₂ : ContinuousAt (fun _ : ℝ => (-2 : ℝ)) u := continuousAt_const
  exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    ((show ∀ᶠ t in 𝓝 u, 0 < t from Ioi_mem_nhds hu).mono fun _ hx =>
      axisComplementNome_hasDerivAt hx)
    ((h₂.div ha (axisA_pos hu).2.ne').mul hq)

theorem nomeTau_differentiable {u : ℝ} (hu : 0 < u) :
    DifferentiableAt ℝ nomeTau (axisNome u) := by
  have ha := ((axisSquare_differentiable₃ axisPsiOne_secondOrder) u hu).1
  have hq := axisNome_hasDerivAt hu
  have hq0 : 0 < axisNome u := exp_pos _
  have hs := (hasDerivAt_sqrt hq0.ne').comp u hq
  have hs' : DifferentiableAt ℝ (fun t => 8 * sqrt (axisNome t)) u :=
    (hs.const_mul 8).differentiableAt
  have hD := ha.div hs' (mul_ne_zero (by norm_num) (sqrt_pos.mpr hq0).ne')
  have hE : nomeTau ∘ axisNome =ᶠ[𝓝 u] fun t => axisAOne t / (8 * sqrt (axisNome t)) :=
    (show ∀ᶠ t in 𝓝 u, 0 < t from Ioi_mem_nhds hu).mono fun x hx => by
      change nomeTau (axisNome x) = axisAOne x / (8 * sqrt (axisNome x))
      have hroot : 0 < sqrt (axisNome x) := sqrt_pos.mpr (exp_pos _)
      apply (eq_div_iff (mul_ne_zero (by norm_num) hroot.ne')).mpr
      rw [(axis_nome_modes hx).2.1]
      ring
  have hd := (mul_pos (div_pos (by norm_num : (0 : ℝ) < 2) (axisA_pos hu).1) hq0).ne'
  exact differentiableAt_of_nome_pullback (axisNome_strictDeriv hu) hd
    (hD.congr_of_eventuallyEq hE)

theorem nomePi_pos {u : ℝ} (hu : 0 < u) :
    0 < nomePi (axisComplementNome u) := by
  rw [nomePi, thetaThreeNome, thetaFourNome, (axis_nome_arguments u).2]
  exact mul_pos (gaussianTheta_positive 0 (axisPeriod_pos hu))
    (thetaFour_positive (axisPeriod_pos hu))

theorem nomePi_differentiable {u : ℝ} (hu : 0 < u) :
    DifferentiableAt ℝ nomePi (axisComplementNome u) := by
  have ha := (((axisSquare_differentiable₃ axisPsiTwo_secondOrder) u hu).1.hasDerivAt.div_const 2)
  have ha0 := (div_pos (axisA_pos hu).2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hD := ((hasDerivAt_sqrt ha0).comp u ha).differentiableAt
  have hE : nomePi ∘ axisComplementNome =ᶠ[𝓝 u] fun t => sqrt (axisATwo t / 2) :=
    (show ∀ᶠ t in 𝓝 u, 0 < t from Ioi_mem_nhds hu).mono fun x hx => by
      obtain ⟨_, _, _, _, _, hb, _, _⟩ := axis_nome_modes hx
      change nomePi (axisComplementNome x) = sqrt (axisATwo x / 2)
      rw [hb, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        sqrt_sq (nomePi_pos hx).le]
  have hq0 : 0 < axisComplementNome u := exp_pos _
  have hd := (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0)
    (axisA_pos hu).2) hq0).ne
  exact differentiableAt_of_nome_pullback (axisComplementNome_strictDeriv hu) hd
    (hD.congr_of_eventuallyEq hE)

def nomeChi (q : ℝ) : ℝ := nomeTau q + 2 * parameterEuler nomeTau q

def nomePiOne (q : ℝ) : ℝ := -4 * parameterEuler nomePi q

def nomePiTwo (q : ℝ) : ℝ :=
  (nomePiOne q^2 - nomePi q^2 * thetaTwoNome q^8) / 4

theorem axisAOne_nome_derivative {u : ℝ} (hu : 0 < u) :
    let q := axisNome u
    deriv axisAOne u = 1 + 2 * parameterEuler nomeTau q / nomeTau q ∧
    deriv axisAOne u = nomeChi q / nomeTau q := by
  let q := axisNome u
  have hq0 : 0 < q := exp_pos _
  have hroot := sqrt_pos.mpr hq0
  have hA : axisAOne u = 8 * sqrt q * nomeTau q := (axis_nome_modes hu).2.1
  have hpos := (axisA_pos hu).1
  have hτ : nomeTau q ≠ 0 := fun h => hpos.ne' (by simpa [q, h] using hA)
  have hs := (hasDerivAt_sqrt hq0.ne').comp u (axisNome_hasDerivAt hu)
  have ht := (nomeTau_differentiable hu).hasDerivAt.comp u (axisNome_hasDerivAt hu)
  have hE : axisAOne =ᶠ[𝓝 u] fun t => 8 * (sqrt (axisNome t) * nomeTau (axisNome t)) :=
    (show ∀ᶠ t in 𝓝 u, 0 < t from Ioi_mem_nhds hu).mono fun x hx => by
      simpa only [mul_assoc] using (axis_nome_modes hx).2.1
  have hD := (((hs.mul ht).const_mul 8).congr_of_eventuallyEq hE).deriv
  change deriv axisAOne u = 8 *
    (1 / (2 * sqrt q) * (2 / axisAOne u * q) * nomeTau q +
      sqrt q * (deriv nomeTau q * (2 / axisAOne u * q))) at hD
  have hS := sq_sqrt hq0.le
  have hform : deriv axisAOne u = 1 + 2 * parameterEuler nomeTau q / nomeTau q := by
    calc
      _ = q / (sqrt q)^2 + 2 * (q * deriv nomeTau q) / nomeTau q := by
        rw [hD, hA]
        field_simp [hroot.ne', hτ]
      _ = _ := by rw [hS, div_self hq0.ne', parameterEuler]
  refine ⟨hform, ?_⟩
  rw [hform, nomeChi, add_div, div_self hτ]

theorem axisATwo_nome_derivative {u : ℝ} (hu : 0 < u) :
    let r := axisComplementNome u
    deriv axisATwo u = nomePiOne r / nomePi r ∧
    deriv (deriv axisATwo) u = nomePiTwo r / nomePi r ^ 4 := by
  let r := axisComplementNome u
  obtain ⟨_, _, _, _, _, hA, _, _⟩ := axis_nome_modes hu
  change axisATwo u = 2 * nomePi r ^ 2 at hA
  have hp : nomePi r ≠ 0 := (nomePi_pos hu).ne'
  have h := ((nomePi_differentiable hu).hasDerivAt.comp u
    (axisComplementNome_hasDerivAt hu)).pow 2
  have heq : axisATwo =ᶠ[𝓝 u] fun t => 2 * nomePi (axisComplementNome t)^2 :=
    (show ∀ᶠ t in 𝓝 u, 0 < t from Ioi_mem_nhds hu).mono fun x hx =>
      (axis_nome_modes hx).2.2.2.2.2.1
  have hD := ((h.const_mul 2).congr_of_eventuallyEq heq).deriv
  change deriv axisATwo u = 2 *
    ((2 : ℝ) * nomePi r ^ (2 - 1 : ℕ) * (deriv nomePi r * (-2 / axisATwo u * r))) at hD
  have hderiv : deriv axisATwo u = nomePiOne r / nomePi r := by
    rw [hD, nomePiOne, parameterEuler, hA]
    norm_num
    field_simp [hp]
    ring
  refine ⟨hderiv, ?_⟩
  have hI := (axisA_nome_first_integrals hu).2
  change 2 * axisATwo u * deriv (deriv axisATwo) u =
    deriv axisATwo u ^ 2 - thetaTwoNome r ^ 8 at hI
  rw [hderiv, hA] at hI
  change deriv (deriv axisATwo) u = nomePiTwo r / nomePi r ^ 4
  rw [nomePiTwo]
  field_simp [hp] at hI ⊢
  linear_combination hI

theorem axisAOne_complement_derivative {u : ℝ} (hu : 0 < u) :
    deriv axisAOne u = deriv axisATwo u * axisPeriod u ^ 2 + 4 * axisPeriod u / π := by
  have hA := ((axisSquare_differentiable₃ axisPsiTwo_secondOrder) u hu).1.hasDerivAt
  have hs := axisPeriod_hasDerivAt hu
  have hE : axisAOne =ᶠ[𝓝 u] fun t => axisATwo t * axisPeriod t ^ 2 :=
    (show ∀ᶠ t in 𝓝 u, 0 < t from Ioi_mem_nhds hu).mono fun _ hx =>
      (axisNome_period_relations hx).2.2.2.2
  have h := ((hA.mul (hs.pow 2)).congr_of_eventuallyEq hE).deriv
  norm_num [Pi.pow_apply] at h
  change deriv axisAOne u = deriv axisATwo u * axisPeriod u ^ 2 +
    axisATwo u * (2 * axisPeriod u * (2 / (π * axisATwo u))) at h
  rw [h]
  field_simp [pi_ne_zero, (axisA_pos hu).2.ne']
  ring

def nomeAOne (q : ℝ) : ℝ := 8 * sqrt q * nomeTau q

def nomeATwo (q : ℝ) : ℝ := 2 * nomePi q ^ 2

theorem axis_nome_log_derivatives {u : ℝ} (hu : 0 < u) :
    deriv axisAOne u = 2 * parameterEuler (log ∘ nomeAOne) (axisNome u) ∧
    deriv axisATwo u = -2 * parameterEuler (log ∘ nomeATwo) (axisComplementNome u) := by
  obtain ⟨ha, hb⟩ := axisA_pos hu
  obtain ⟨_, haq, _, _, _, hbr, _, _⟩ := axis_nome_modes hu
  have hq : nomeAOne (axisNome u) = axisAOne u := haq.symm
  have hr : nomeATwo (axisComplementNome u) = axisATwo u := hbr.symm
  have hs := (hasDerivAt_sqrt (exp_ne_zero (-axisEll u))).differentiableAt
  have hdq : DifferentiableAt ℝ nomeAOne (axisNome u) :=
    (hs.const_mul 8).mul (nomeTau_differentiable hu)
  have hdr : DifferentiableAt ℝ nomeATwo (axisComplementNome u) :=
    ((nomePi_differentiable hu).pow 2).const_mul 2
  have hlq := ((hasDerivAt_log (hq.symm ▸ ha.ne')).differentiableAt).comp (axisNome u) hdq
  have hlr := ((hasDerivAt_log (hr.symm ▸ hb.ne')).differentiableAt).comp
    (axisComplementNome u) hdr
  have ha' := ((axisSquare_differentiable₃ axisPsiOne_secondOrder) u hu).1.hasDerivAt
  have hb' := ((axisSquare_differentiable₃ axisPsiTwo_secondOrder) u hu).1.hasDerivAt
  have he : ∀ᶠ t in 𝓝 u, 0 < t := Ioi_mem_nhds hu
  have hEq : (fun t => log (nomeAOne (axisNome t))) =ᶠ[𝓝 u] fun t => log (axisAOne t) :=
    he.mono fun _ hx => congrArg log (axis_nome_modes hx).2.1.symm
  have hEr : (fun t => log (nomeATwo (axisComplementNome t))) =ᶠ[𝓝 u] fun t => log (axisATwo t) :=
    he.mono fun _ hx => congrArg log (axis_nome_modes hx).2.2.2.2.2.1.symm
  have Hq := (((hasDerivAt_log ha.ne').comp u ha').congr_of_eventuallyEq hEq).deriv
  have Hr := (((hasDerivAt_log hb.ne').comp u hb').congr_of_eventuallyEq hEr).deriv
  change deriv (fun t => (log ∘ nomeAOne) (axisNome t)) u =
    (axisAOne u)⁻¹ * deriv axisAOne u at Hq
  change deriv (fun t => (log ∘ nomeATwo) (axisComplementNome t)) u =
    (axisATwo u)⁻¹ * deriv axisATwo u at Hr
  rw [(axis_nome_pullback hu (log ∘ nomeAOne)).1 hlq] at Hq
  rw [(axis_nome_pullback hu (log ∘ nomeATwo)).2 hlr] at Hr
  constructor
  · field_simp [ha.ne'] at Hq
    linear_combination -Hq
  · field_simp [hb.ne'] at Hr
    linear_combination -Hr

def nomeKernelC (q : ℝ) : ℝ :=
  nomeTau q ^ 3 * (thetaThreeNome q ^ 4 + thetaTwoNome q ^ 4) * thetaFourNome q ^ 8 +
  3 * nomeChi q * (nomeChi q ^ 2 - nomeTau q ^ 2 * thetaFourNome q ^ 8) -
  256 * q * nomeTau q ^ 4 * nomeChi q

def nomeKernelE (q : ℝ) : ℝ :=
  6 * nomeTau q * (3 * nomeChi q ^ 2 - nomeTau q ^ 2 * thetaFourNome q ^ 8) -
  512 * q * nomeTau q ^ 5

def nomeKernelP (q : ℝ) : ℝ := nomeTau q ^ 2 * nomeChi q

theorem axisAOne_nome_square {u : ℝ} (hu : 0 < u) :
    let q := axisNome u
    axisAOne u ^ 2 = 64 * q * nomeTau q ^ 2 := by
  have hq0 : 0 < axisNome u := exp_pos _
  rw [(axis_nome_modes hu).2.1, mul_pow, mul_pow, sq_sqrt hq0.le]
  norm_num

/-- The printed reweighting of (B.6) gives the exact q-side numerator in §6.3. -/
theorem axisXiOne_nome_reweighted {u : ℝ} (hu : 0 < u) :
    let q := axisNome u;
    -4 * π^2 * axisAOne u * nomeTau q^3 * axisXiOne u =
      (axisEll u^2 - π^2) * nomeKernelC q - axisEll u * nomeKernelE q + 24 * nomeKernelP q := by
  let q := axisNome u
  have ha : axisAOne u = 8 * sqrt q * nomeTau q := (axis_nome_modes hu).2.1
  have ht : nomeTau q ≠ 0 := fun hz => (axisA_pos hu).1.ne' (by simp [hz] at ha; exact ha)
  have hd := (axisAOne_nome_derivative hu).2
  have h := axisXiOne_nome_formula hu
  dsimp only at h
  rw [hd, axisAOne_nome_square hu] at h
  change -4 * π^2 * axisAOne u * nomeTau q^3 * axisXiOne u = _
  unfold nomeKernelC nomeKernelE nomeKernelP
  dsimp only [q] at h ht ⊢
  field_simp [ht] at h
  linear_combination h

end
end PersymmetricExtremals.Chains.SineContinuum
