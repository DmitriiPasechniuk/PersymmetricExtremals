import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# The Rayleigh supremum of an operator `A ≥ I`

For a bounded symmetric operator `A ≥ I` on a real Hilbert space, `A` is invertible and
`sup_{φ ≠ 0} ⟨u,φ⟩²/⟨φ,Aφ⟩ = ⟨u,A⁻¹u⟩` for every `u`.
-/

namespace PersymmetricExtremals.Chains.StringMeasure

open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A bounded symmetric operator `A ≥ I` is invertible (Lax–Milgram). -/
theorem rayleigh_isUnit {A : E →L[ℝ] E} (hA : ∀ x y : E, ⟪A x,y⟫_ℝ=⟪x,A y⟫_ℝ)
    (hI : ∀ x : E, ⟪x,x⟫_ℝ≤⟪x,A x⟫_ℝ) : IsUnit A := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp A
  have hB : IsCoercive B := by
    refine ⟨1,one_pos,fun u => ?_⟩
    change 1*‖u‖*‖u‖≤⟪A u,u⟫_ℝ
    rw [hA,one_mul,← real_inner_self_eq_norm_mul_norm]
    exact hI u
  let e := hB.continuousLinearEquivOfBilin
  have he : (e : E →L[ℝ] E)=A := by
    ext v
    apply ext_inner_right ℝ
    intro w
    change ⟪e v,w⟫_ℝ=⟪A v,w⟫_ℝ
    rw [IsCoercive.continuousLinearEquivOfBilin_apply]
    rfl
  refine ⟨⟨A,(e.symm : E →L[ℝ] E),?_,?_⟩,rfl⟩
  · rw [← he]; ext v; simp
  · rw [← he]; ext v; simp

/-- The Rayleigh supremum: for a bounded symmetric operator `A ≥ I` and every `u`,
  `sup_{φ ≠ 0} ⟨u,φ⟩²/⟨φ,Aφ⟩ = ⟨u,A⁻¹u⟩`. -/
theorem rayleigh_inverse_supremum {A : E →L[ℝ] E} (hA : ∀ x y : E, ⟪A x,y⟫_ℝ=⟪x,A y⟫_ℝ)
    (hI : ∀ x : E, ⟪x,x⟫_ℝ≤⟪x,A x⟫_ℝ) (u : E) :
    sSup ((fun φ : E => ⟪u,φ⟫_ℝ^2/⟪φ,A φ⟫_ℝ) '' {φ | φ≠0})=⟪u,Ring.inverse A u⟫_ℝ := by
  have hU := rayleigh_isUnit hA hI
  let v := Ring.inverse A u
  have hv : A v=u := by
    have h := Ring.mul_inverse_cancel A hU
    change (A*Ring.inverse A) u=u
    rw [h]; rfl
  have hP {x : E} (hx : x≠0) : 0<⟪x,A x⟫_ℝ :=
    (real_inner_self_pos.2 hx).trans_le (hI x)
  by_cases hu : u=0
  · have hv0 : v=0 := by
      have h := Ring.inverse_mul_cancel A hU
      change Ring.inverse A u=0
      rw [hu,map_zero]
    change _=⟪u,v⟫_ℝ
    rw [hu,inner_zero_left]
    have hsub : ((fun φ : E => ⟪(0:E),φ⟫_ℝ^2/⟪φ,A φ⟫_ℝ) '' {φ | φ≠0})⊆{0} := by
      rintro r ⟨x,_,rfl⟩
      simp
    rcases Set.subset_singleton_iff_eq.1 hsub with h | h
    · rw [h,Real.sSup_empty]
    · rw [h,csSup_singleton]
  have hv₀ : v≠0 := by
    intro hz
    exact hu (by rw [← hv,hz,map_zero])
  have hVu : ⟪u,v⟫_ℝ=⟪v,A v⟫_ℝ := by rw [hv,real_inner_comm]
  have hCS (x : E) : ⟪v,A x⟫_ℝ^2≤⟪v,A v⟫_ℝ*⟪x,A x⟫_ℝ := by
    have hq : ∀ t : ℝ, 0≤⟪x,A x⟫_ℝ*(t*t)+2*⟪v,A x⟫_ℝ*t+⟪v,A v⟫_ℝ := by
      intro t
      have h0 := (real_inner_self_nonneg (x := v+t•x)).trans (hI (v+t•x))
      have hs : ⟪x,A v⟫_ℝ=⟪v,A x⟫_ℝ := by rw [← hA,real_inner_comm]
      rw [map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
        real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,hs] at h0
      nlinarith [h0]
    have hd := discrim_le_zero hq
    unfold discrim at hd
    nlinarith [hd]
  have hG : IsGreatest ((fun φ : E => ⟪u,φ⟫_ℝ^2/⟪φ,A φ⟫_ℝ) '' {φ | φ≠0}) ⟪u,v⟫_ℝ := by
    constructor
    · refine ⟨v,hv₀,?_⟩
      change ⟪u,v⟫_ℝ^2/⟪v,A v⟫_ℝ=⟪u,v⟫_ℝ
      rw [hVu,pow_two,mul_div_cancel_right₀ _ (hP hv₀).ne']
    · rintro r ⟨x,hx,rfl⟩
      change ⟪u,x⟫_ℝ^2/⟪x,A x⟫_ℝ≤⟪u,v⟫_ℝ
      apply (div_le_iff₀ (hP hx)).2
      have hI' : ⟪u,x⟫_ℝ=⟪v,A x⟫_ℝ := by rw [← hv,hA]
      rw [hI',hVu]
      exact hCS x
  exact hG.csSup_eq

end

end PersymmetricExtremals.Chains.StringMeasure
