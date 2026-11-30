import PersymmetricExtremals.Finite.CosineUniformCoefficients
import PersymmetricExtremals.Finite.CosineUniformGround
import PersymmetricExtremals.Finite.CosineVolterraStep

namespace PersymmetricExtremals.Finite.CosineModel

open Real Chains
noncomputable section

variable {γ d : ℝ}

/-- The one-step majorant on the comparison polynomials. -/
theorem cosine_volterra_step_bound (hγ : 0<γ) (hd : 0<d) :
    ∃ K > (0:ℝ), ∀ n : ℕ, ∀ l<n, ((l:ℝ)+1)≤((n:ℝ)+1)/2+2 →
      ∀ z : ℂ, ∀ R : ℝ,
      let top : ℂ := topNode n γ d
      let p (j : ℕ) := complexModelValue n hγ hd j z
      let u (j : ℕ) := complexModelValue n hγ hd j top
      (∀ j≤l, ‖p j/u j‖≤R) →
      ‖p (l+1)/u (l+1)-p l/u l‖≤ K*‖z-top‖*((l:ℝ)+1)*R := by
  obtain ⟨A,hA,hCoeff⟩ := cosine_uniform_coefficients hγ hd
  obtain ⟨G,hG,hGround,_⟩ := cosine_uniform_ground hγ hd
  refine ⟨A*G^4,by positivity,?_⟩
  intro n l hl hRange z R
  dsimp only
  intro hR
  let J := model n γ d hγ hd
  let hJ := model_irreducible (n := n) hγ hd
  let top : ℂ := topNode n γ d
  let p (j : ℕ) := complexModelValue n hγ hd j z
  let u (j : ℕ) := complexModelValue n hγ hd j top
  let v (j : ℕ) := (u j).re
  let a := recurrenceLink J (l+1)
  let w := ((l:ℝ)+1)^γ
  let Q := ∑ j ∈ Finset.range (l+1), u j*p j
  let D := ((a:ℂ)*u l*u (l+1))
  have hA₀ : 0<a := recurrenceLink_pos hJ hl
  have hA₁ : A⁻¹≤a := by
    let i : Fin n := ⟨l,hl⟩
    change A⁻¹≤recurrenceLink J (i.val+1)
    rw [model_recurrenceLink_eq_entry hγ hd i]
    exact (hCoeff n i hRange).1
  have hw : 0<w := by dsimp only [w]; positivity
  have hRN : 0≤R := (norm_nonneg _).trans (hR 0 (Nat.zero_le _))
  have hU (i : ℕ) (hi : i≤n) : u i=(ground n γ d hγ hd ⟨i,Nat.lt_succ_of_le hi⟩:ℂ) := by
    exact complexModelValue_top hγ hd (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (n+1))
  have hV (i : ℕ) (hi : i≤n) : v i=ground n γ d hγ hd ⟨i,Nat.lt_succ_of_le hi⟩ := by
    dsimp only [v]
    rw [hU i hi,Complex.ofReal_re]
  have hv (i : ℕ) (hi : i≤n) : 0<v i := by
    rw [hV i hi]
    exact groundState_pos J hJ _
  have hNorm (i : ℕ) (hi : i≤n) : ‖u i‖=v i := by
    rw [hU i hi,Complex.norm_real,Real.norm_eq_abs,← hV i hi,abs_of_pos (hv i hi)]
  have hLo (i : ℕ) (hi₁ : l ≤ i) (hi₂ : i≤l+1) : G⁻¹*w≤v i := by
    have hi : i≤n := hi₂.trans (Nat.succ_le_of_lt hl)
    have hir : (i:ℝ)≤((n:ℝ)+1)/2+2 := by
      have H : (i:ℝ)≤(l:ℝ)+1 := by exact_mod_cast hi₂
      exact H.trans hRange
    have hw' : w≤((i:ℝ)+1)^γ := by
      have H : (l:ℝ) ≤ i := by exact_mod_cast hi₁
      exact rpow_le_rpow (by positivity) (add_le_add H le_rfl) hγ.le
    rw [hV i hi]
    exact (mul_le_mul_of_nonneg_left hw' (by positivity)).trans
      (hGround n ⟨i,Nat.lt_succ_of_le hi⟩ hir).1
  have hHi (i : ℕ) (hi : i≤l) : v i≤G*w := by
    have hi' := hi.trans hl.le
    have hi₀ : (i:ℝ)≤l := by exact_mod_cast hi
    have hir : (i:ℝ)≤((n:ℝ)+1)/2+2 := by linarith only [hi₀,hRange]
    have hw' : ((i:ℝ)+1)^γ≤w := rpow_le_rpow (by positivity) (add_le_add hi₀ le_rfl) hγ.le
    rw [hV i hi']
    exact (hGround n ⟨i,Nat.lt_succ_of_le hi'⟩ hir).2.trans
      (mul_le_mul_of_nonneg_left hw' hG.le)
  have hNode (j : ℕ) (hj : j≤l) : ‖u j*p j‖≤R*(G*w)^2 := by
    have hj' := hj.trans hl.le
    have H := hR j hj
    rw [norm_div,hNorm j hj'] at H
    have hP : ‖p j‖≤R*v j := (div_le_iff₀ (hv j hj')).mp H
    rw [norm_mul,hNorm j hj']
    calc
      _ ≤ v j*(R*v j) := mul_le_mul_of_nonneg_left hP (hv j hj').le
      _ = R*(v j)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv j hj').le (hHi j hj) 2) hRN
  have hNum : ‖Q‖≤((l:ℝ)+1)*(R*(G*w)^2) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (l+1), ‖u j*p j‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range (l+1), R*(G*w)^2 := Finset.sum_le_sum fun _ hj =>
        hNode _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
  have hDom := Nat.succ_le_of_lt hl
  have hDen : ‖D‖=a*v l*v (l+1) := by
    dsimp only [D]
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA₀,
      hNorm l hl.le,hNorm (l+1) hDom]
  have hDenLo : A⁻¹*(G⁻¹*w)^2≤‖D‖ := by
    rw [hDen,mul_assoc]
    refine mul_le_mul hA₁ ?_ (sq_nonneg _) hA₀.le
    rw [pow_two]
    exact mul_le_mul (hLo l le_rfl (Nat.le_succ _)) (hLo (l+1) (Nat.le_succ _) le_rfl)
      (by positivity) (hv l hl.le).le
  have hDenPos : 0<A⁻¹*(G⁻¹*w)^2 := by positivity
  have hF : ‖Q‖/‖D‖≤A*G^4*((l:ℝ)+1)*R := by
    calc
      _ ≤ (((l:ℝ)+1)*(R*(G*w)^2))/‖D‖ := div_le_div_of_nonneg_right hNum (norm_nonneg _)
      _ ≤ (((l:ℝ)+1)*(R*(G*w)^2))/(A⁻¹*(G⁻¹*w)^2) :=
        div_le_div_of_nonneg_left (by positivity) hDenPos hDenLo
      _ = _ := by field_simp [hA.ne',hG.ne',hw.ne']
  change ‖p (l+1)/u (l+1)-p l/u l‖≤ A*G^4*‖z-top‖*((l:ℝ)+1)*R
  rw [model_volterra_step hγ hd z hl]
  change ‖(z-top)*(Q/D)‖≤_
  rw [norm_mul,norm_div]
  calc
    _ ≤ ‖z-top‖*(A*G^4*((l:ℝ)+1)*R) := mul_le_mul_of_nonneg_left hF (norm_nonneg _)
    _ = _ := by ring

end
end PersymmetricExtremals.Finite.CosineModel
