import PersymmetricExtremals.Finite.CosineSmallEnvelope

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set Chains
noncomputable section

/-- The real Perron numerator and denominator used in the small-angle estimate. -/
theorem cosine_volterra_ground_bounds {γ d : ℝ} (hγ : 0<γ) (hd : 0<d) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ l<n, ((l:ℝ)+1)≤((n:ℝ)+1)/2+2 →
      let u (j : ℕ) := (complexModelValue n hγ hd j (topNode n γ d:ℂ)).re
      let a := recurrenceLink (model n γ d hγ hd) (l+1)
      (∑ j ∈ Finset.range (l+1), (u j)^2)≤C*((l:ℝ)+1)^(2*γ+1) ∧
        ((l:ℝ)+1)^(2*γ)/C≤a*u l*u (l+1) := by
  obtain ⟨A,hA,hCoeff⟩ := cosine_uniform_coefficients hγ hd
  obtain ⟨G,hG,hGround,_⟩ := cosine_uniform_ground hγ hd
  let C := max (G^2) (A*G^2)
  have hC : 0<C := (sq_pos_of_pos hG).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro n l hl hRange
  let u (j : ℕ) := (complexModelValue n hγ hd j (topNode n γ d:ℂ)).re
  let a := recurrenceLink (model n γ d hγ hd) (l+1)
  let x := (l:ℝ)+1
  let L := G⁻¹*x^γ
  have hx : 0<x := by dsimp only [x]; positivity
  have hL : 0<L := by dsimp only [L]; positivity
  have hU (j : ℕ) (hj : j≤l+1) :
      u j=ground n γ d hγ hd ⟨j,Nat.lt_succ_of_le (hj.trans (Nat.succ_le_of_lt hl))⟩ := by
    dsimp only [u]
    rw [complexModelValue_top hγ hd ⟨j,Nat.lt_succ_of_le (hj.trans (Nat.succ_le_of_lt hl))⟩,
      Complex.ofReal_re]
  have hBounds (j : ℕ) (hj : j≤l+1) :
      G⁻¹*((j:ℝ)+1)^γ≤u j ∧ u j≤G*((j:ℝ)+1)^γ := by
    rw [hU j hj]
    have H : (j:ℝ)≤(l:ℝ)+1 := by exact_mod_cast hj
    exact hGround n ⟨j,Nat.lt_succ_of_le (hj.trans (Nat.succ_le_of_lt hl))⟩ (H.trans hRange)
  change (∑ j ∈ Finset.range (l+1), (u j)^2)≤C*x^(2*γ+1) ∧ x^(2*γ)/C≤a*u l*u (l+1)
  constructor
  · have hSq (j : ℕ) (hj : j∈Finset.range (l+1)) : (u j)^2≤(G*x^γ)^2 := by
      have hj₀ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      obtain ⟨hPos,hUp⟩ := hBounds j (hj₀.trans (Nat.le_succ _))
      have hJl : (j:ℝ)≤l := by exact_mod_cast hj₀
      have hJu : (j:ℝ)+1≤x := add_le_add hJl (le_refl (1:ℝ))
      have hU₀ : 0≤u j := (by positivity : 0≤G⁻¹*((j:ℝ)+1)^γ).trans hPos
      exact pow_le_pow_left₀ hU₀ (hUp.trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hJu hγ.le) hG.le)) 2
    calc
      _ ≤ ∑ _ ∈ Finset.range (l+1), (G*x^γ)^2 := Finset.sum_le_sum hSq
      _ = G^2*x^(2*γ+1) := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
        change x*(G*x^γ)^2=_
        rw [mul_pow,← rpow_mul_natCast hx.le,show γ*((2:ℕ):ℝ)=2*γ by push_cast; ring,
          rpow_add hx, rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hx.le _)
  · have hA₁ : A⁻¹≤a := by
      let i : Fin n := ⟨l,hl⟩
      change A⁻¹≤recurrenceLink (model n γ d hγ hd) (i.val+1)
      rw [model_recurrenceLink_eq_entry hγ hd i]
      exact (hCoeff n i hRange).1
    have ha : 0<a := (inv_pos_of_pos hA).trans_le hA₁
    have hUL : L≤u l := (hBounds l (Nat.le_succ _)).1
    have hUR : L≤u (l+1) := by
      refine (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hG.le)).trans (hBounds (l+1) le_rfl).1
      apply rpow_le_rpow hx.le _ hγ.le
      dsimp only [x]
      push_cast
      linarith
    calc
      _ ≤ x^(2*γ)/(A*G^2) := div_le_div_of_nonneg_left (rpow_nonneg hx.le _) (by positivity)
        (le_max_right _ _)
      _ = A⁻¹*L*L := by
        dsimp only [L]
        rw [show 2*γ=γ+γ by ring,rpow_add hx]
        field_simp [hA.ne',hG.ne']
      _ ≤ a*u l*u (l+1) :=
        mul_le_mul (mul_le_mul hA₁ hUL hL.le ha.le) hUR hL.le (mul_nonneg ha.le (hL.le.trans hUL))

/-- The quadratic perturbation in the printed angular variables. -/
theorem cosine_envelope_top_shift {γ d : ℝ} (hγ : 0<γ) (hd : 0<d) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ θ∈cosineEnvelopeStrip n,
      ‖Complex.cos θ-(topNode n γ d:ℂ)‖≤C*(‖θ‖+step n γ d)^2 := by
  let K := exp (π+4)+1
  let D := max (1:ℝ) γ
  have hK : 0<K := by dsimp only [K]; positivity
  have hD : 0<D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K*(2*D^2),by positivity,?_⟩
  intro n θ hθ
  let r := ‖θ‖
  let h := step n γ d
  have hr : 0≤r := norm_nonneg _
  have hh : 0<h := step_pos hγ hd
  have hP : r≤D*(r+h) := by
    have H : r≤r+h := le_add_of_nonneg_right hh.le
    exact H.trans (le_mul_of_one_le_left (add_nonneg hr hh.le) (le_max_left _ _))
  have hQ : γ*h≤D*(r+h) := mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left hr) hh.le hD.le
  calc
    _ ≤ K*(r^2+(γ*h)^2) := cosine_envelope_top_quadratic hγ hd hθ
    _ ≤ K*((D*(r+h))^2+(D*(r+h))^2) := mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ hr hP 2) (pow_le_pow_left₀ (mul_nonneg hγ.le hh.le) hQ 2)) hK.le
    _ = _ := by ring

end
end PersymmetricExtremals.Finite.CosineModel
