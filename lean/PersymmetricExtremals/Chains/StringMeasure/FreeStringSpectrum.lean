import PersymmetricExtremals.Chains.StringMeasure.BoundedConvolution
import PersymmetricExtremals.Chains.StringMeasure.KernelLevelOrder

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState Sobolev MeasureTheory Filter Set
open scoped InnerProductSpace

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

private theorem stringEigenRep_zero : stringEigenRep m hm hc (0 : m.space) = 0 := by
  funext y
  dsimp only [stringEigenRep,kernelEigenRep]
  rw [map_zero,← packing_reproducing,inner_zero_right,zero_div,Pi.zero_apply]

theorem stringEigenRep_nonzero {a : ℝ} (ha : a ≠ 0) {g : m.space} (hg : g ≠ 0)
    (he : m.kernel g = a • g) : stringEigenRep m hm hc g ≠ 0 := by
  intro hz
  have hraw : kernelEigenRep m g = 0 := by
    funext x
    let e := coordinateIso m hm hc
    have hx := congrFun hz (e x)
    change kernelEigenRep m g (e.symm (e x))/uMinus m hm (e.symm (e x)) = 0 at hx
    rw [e.symm_apply_apply] at hx
    exact (div_eq_zero_iff.mp hx).resolve_right ((normalized_ground_solutions m hm hc).2.2.1 x).1.ne'
  have h := (kernelEigen_derivative m ha he).1
  rw [hraw] at h
  have hgj : (⇑g : ℝ → ℝ) =ᵐ[m.measure] 0 := by
    filter_upwards [h] with x hx
    change 0 = a*g x at hx
    exact (mul_eq_zero.1 hx.symm).resolve_left ha
  exact hg (Lp.ext (hgj.trans (Lp.coeFn_zero ℝ 2 m.measure).symm))

theorem freeString_nonzero_kernelEigen {τ : ℝ} {f : ℝ → ℝ} (hf : FreeStringMode m hm hc τ f)
    (hn : f ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ ∃ g : m.space, g ≠ 0 ∧
      m.kernel g = a • g ∧ f = stringEigenRep m hm hc g ∧ τ = stringLevel m hm a := by
  let c := coupling m + τ/varpi m hm
  have hc' : c ≠ 0 := by
    intro hz
    let u (x : ℝ) := uMinus m hm x * f (coordinate m hm x)
    obtain ⟨d,hd,hda,he⟩ := freeString_pullback m hm hc hf
    obtain ⟨M,hM⟩ := freeString_pullback_bounded m hm hc hf.bounded
    have hu : ∀ᵐ x, HasDerivAt d (u x-2*(0:ℝ)) x := by
      have H := he
      change ∀ᵐ x, HasDerivAt d ((1-c*m.value x)*u x) x at H
      simpa only [hz,zero_mul,sub_zero,one_mul,mul_zero] using H
    have hzI := integrable_zero ℝ ℝ (volume : Measure ℝ)
    have hU := bounded_eq_convolution (j := (0 : ℝ → ℝ)) hzI hd hda hu M hM
    apply hn
    funext y
    let e := coordinateIso m hm hc
    let x := e.symm y
    have hx : u x = packingRep (convolution (0:ℝ→ℝ)) x := congrFun hU x
    rw [convolution_rep hzI] at hx
    have hx' : uMinus m hm x * f y = 0 := by
      change uMinus m hm x * f (e (e.symm y)) = _ at hx
      simpa only [e.apply_symm_apply, Pi.zero_apply, mul_zero,integral_zero] using hx
    exact (mul_eq_zero.1 hx').resolve_left ((normalized_ground_solutions m hm hc).2.2.1 x).1.ne'
  obtain ⟨g,hg,hrep⟩ := freeString_kernelEigen m hm hc hf hc'
  let a := 2/c
  have ha : a ≠ 0 := div_ne_zero (by norm_num) hc'
  have hg' : g ≠ 0 := fun hz => hn (hrep.symm.trans (hz ▸ stringEigenRep_zero m hm hc))
  have hτ : stringLevel m hm a = τ := by
    unfold stringLevel
    change varpi m hm*(2/(2/c)-coupling m) = τ
    rw [div_div_eq_mul_div, mul_comm (2:ℝ), mul_div_cancel_right₀ c (by norm_num : (2:ℝ) ≠ 0)]
    dsimp only [c]
    rw [add_sub_cancel_left]
    field_simp [(varpi_pos m hm hc).ne']
  exact ⟨a,ha,g,hg',hg,hrep.symm,hτ.symm⟩

theorem freeString_level_top :
    stringLevel m hm (m.eigenvalue 0) = 0 := by
  simp [stringLevel,coupling]

theorem freeString_ground_mode :
    ∃ g : m.space, g ≠ 0 ∧ m.kernel g = m.eigenvalue 0 • g ∧
      stringEigenRep m hm hc g = fun _ => 1 := by
  have hμ := packingKernel_eigenvalue_pos m hm 0
  have hC : coupling m + 0/varpi m hm ≠ 0 := by
    simp only [zero_div,add_zero,coupling]
    exact (div_pos (by norm_num) hμ).ne'
  have hf : FreeStringMode m hm hc 0 (fun _ => 1) :=
    (freeString_zero_mode m hm hc).2 ⟨1,rfl⟩
  obtain ⟨g,hg,hrep⟩ := freeString_kernelEigen m hm hc hf hC
  have ha : 2/(coupling m+0/varpi m hm) = m.eigenvalue 0 := by
    rw [zero_div,add_zero,coupling,div_div_eq_mul_div,mul_comm (2:ℝ),
      mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine ⟨g,?_,ha ▸ hg,hrep⟩
  intro hz
  rw [hz,stringEigenRep_zero m hm hc] at hrep
  exact zero_ne_one (congrFun hrep 0)

include hc in
theorem freeString_level_tail_pos (n : ℕ) :
    0 < stringLevel m hm (m.eigenvalue (n+1)) := by
  have hμ := packingKernel_eigenvalue_pos m hm (n+1)
  have htop := packingKernel_eigenvalue_pos m hm 0
  have hlt := packingKernel_tail_strict m hm hc n
  unfold stringLevel coupling
  apply mul_pos (varpi_pos m hm hc)
  apply sub_pos.mpr
  apply (div_lt_div_iff₀ htop hμ).2
  linarith

theorem freeString_positive_levels {τ : ℝ} (hτ : 0 < τ) :
    (∃ f : ℝ → ℝ, f ≠ 0 ∧ FreeStringMode m hm hc τ f) ↔
      ∃ n : ℕ, τ = stringLevel m hm (m.eigenvalue (n+1)) := by
  constructor
  · rintro ⟨f,hf,hmf⟩
    obtain ⟨a,ha,g,hg,hK,_,hlevel⟩ := freeString_nonzero_kernelEigen m hm hc hmf hf
    obtain ⟨n,hn⟩ := packingKernel_eigenvalue_exhausts m hg ha hK
    rw [← hn] at hlevel
    cases n with
    | zero =>
      rw [freeString_level_top m hm] at hlevel
      exact (hτ.ne' hlevel).elim
    | succ n => exact ⟨n,hlevel⟩
  · rintro ⟨n,rfl⟩
    have ha := (packingKernel_eigenvalue_pos m hm (n+1)).ne'
    obtain ⟨g,hg,hK⟩ := packingKernel_sorted_eigenvector m hm (n+1)
    exact ⟨stringEigenRep m hm hc g,stringEigenRep_nonzero m hm hc ha hg hK,
      kernelEigen_freeStringMode m hm hc ha hK⟩

end
end PersymmetricExtremals.Chains.StringMeasure
