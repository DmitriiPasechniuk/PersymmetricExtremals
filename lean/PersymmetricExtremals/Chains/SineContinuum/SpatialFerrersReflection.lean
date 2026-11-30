import PersymmetricExtremals.Chains.SineContinuum.SpatialFerrersRealSide

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology
noncomputable section

theorem spatialFerrersQ_reflect (n : ℕ) {x : ℝ} (hx : x∈Ioo (-1:ℝ) 1) :
    ferrersLegendreQ n (-x) = (-1:ℝ)^(n+1)*ferrersLegendreQ n x := by
  let z (v : ℝ) : ℂ := (x:ℂ)+(v:ℂ)*Complex.I
  have hZ : Continuous z := by unfold z; fun_prop
  have hUp : Tendsto z (𝓝[>] (0:ℝ)) (𝓝[{w : ℂ | 0<w.im}] (x:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have he : z 0 = (x:ℂ) := by simp [z]
      rw [← he]
      exact hZ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      simpa [z,Complex.mul_im] using (show 0<v from hv)
  have hDown : Tendsto (fun v => -z v) (𝓝[>] (0:ℝ)) (𝓝[{w : ℂ | w.im<0}] ((-x:ℝ):ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have he : -z 0 = ((-x:ℝ):ℂ) := by simp [z]
      rw [← he]
      exact hZ.neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      simpa [z,Complex.mul_im] using (neg_neg_of_pos (show 0<v from hv))
  have hx' : -x∈Ioo (-1:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hA := (Complex.continuous_re.continuousAt.tendsto.comp
    ((complexLegendreQ_upper_boundary n hx).comp hUp))
  have hB := (Complex.continuous_re.continuousAt.tendsto.comp
    ((complexLegendreQ_lower_boundary n hx').comp hDown))
  have hA' : Tendsto (fun v => (complexLegendreQ n (z v)).re) (𝓝[>] (0:ℝ))
      (𝓝 (ferrersLegendreQ n x)) := by
    change Tendsto (fun v => (complexLegendreQ n (z v)).re) (𝓝[>] (0:ℝ)) _ at hA
    simpa [Complex.mul_re] using hA
  have hB' : Tendsto (fun v => (complexLegendreQ n (-z v)).re) (𝓝[>] (0:ℝ))
      (𝓝 (ferrersLegendreQ n (-x))) := by
    change Tendsto (fun v => (complexLegendreQ n (-z v)).re) (𝓝[>] (0:ℝ)) _ at hB
    simpa [Complex.mul_re] using hB
  have hC : Tendsto (fun v => (complexLegendreQ n (-z v)).re) (𝓝[>] (0:ℝ))
      (𝓝 ((-1:ℝ)^(n+1)*ferrersLegendreQ n x)) := by
    refine (hA'.const_mul ((-1:ℝ)^(n+1))).congr' ?_
    apply Eventually.of_forall
    intro v
    dsimp only
    rw [complexLegendreQ_reflection,show (-1:ℂ)^(n+1)=(((-1:ℝ)^(n+1):ℝ):ℂ) by simp,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact tendsto_nhds_unique hB' hC

theorem spatialFerrers_angle_pair_reflect (n : ℕ) {θ : ℝ} (hθ : θ∈Ioo (0:ℝ) π) :
    ferrersFirstAngle n (π-θ)*ferrersSecondAngle n (π-θ) =
      -(ferrersFirstAngle n θ*ferrersSecondAngle n θ) := by
  have hc : cos θ∈Ioo (-1:ℝ) 1 := by
    have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    constructor <;> nlinarith [sin_sq_add_cos_sq θ,sq_pos_of_pos hs]
  have hp : (-1:ℝ)^n*(-1:ℝ)^(n+1) = -1 := by
    rw [pow_succ (-1:ℝ) n,← mul_assoc,← pow_add,show n+n=2*n by omega,pow_mul]
    norm_num
  change (sqrt (sin (π-θ))*legendre n (cos (π-θ)))*
      (sqrt (sin (π-θ))*ferrersLegendreQ n (cos (π-θ))) =
    -((sqrt (sin θ)*legendre n (cos θ))*(sqrt (sin θ)*ferrersLegendreQ n (cos θ)))
  rw [sin_pi_sub,cos_pi_sub,legendre_neg,spatialFerrersQ_reflect n hc]
  linear_combination (sqrt (sin θ))^2 * legendre n (cos θ) * ferrersLegendreQ n (cos θ) * hp

theorem spatialFerrers_angle_pair_derivative_reflect (n : ℕ) {θ : ℝ} (hθ : θ∈Ioo (0:ℝ) π) :
    spatialFerrersPairDerivative n (π-θ) = spatialFerrersPairDerivative n θ := by
  let P (θ : ℝ) := ferrersFirstAngle n θ*ferrersSecondAngle n θ
  have hθ' : π-θ∈Ioo (0:ℝ) π := ⟨sub_pos.mpr hθ.2,by linarith [hθ.1]⟩
  have hA := (ferrersAngle_pair_hasDerivAt n hθ').differentiableAt.hasDerivAt
  have hB := ((ferrersAngle_pair_hasDerivAt n hθ).differentiableAt.hasDerivAt).neg
  have hX := hA.comp θ ((hasDerivAt_id θ).const_sub π)
  have he : (fun x => P (π-x)) =ᶠ[𝓝 θ] (fun x => -P x) :=
    (isOpen_Ioo.eventually_mem hθ).mono fun _ hx => spatialFerrers_angle_pair_reflect n hx
  have h := (hX.congr_of_eventuallyEq he.symm).unique hB
  change spatialFerrersPairDerivative n (π-θ)*(-1) = -spatialFerrersPairDerivative n θ at h
  linarith only [h]

end
end PersymmetricExtremals.Chains.SineContinuum
