import PersymmetricExtremals.Finite.CosineUniformCoefficients
import PersymmetricExtremals.Finite.CosineVolterraStep

namespace PersymmetricExtremals.Finite.CosineModel

open Real Chains
noncomputable section

variable {γ d : ℝ}

/-- The residual in the constant-coefficient recurrence for the model polynomial. -/
def cosineRecurrenceResidual (n : ℕ) (hγ : 0<γ) (hd : 0<d) (j : ℕ) (z : ℂ) : ℂ :=
  let p (i : ℕ) := complexModelValue n hγ hd i z
  p (j+1)-2*z*p j+p (j-1)

/-- The quadratic coefficient errors give a summable recurrence residual. -/
theorem cosine_recurrence_residual_bound (hγ : 0<γ) (hd : 0<d) {R : ℝ} (hR : 0≤R) :
    ∃ K > (0:ℝ), ∀ n : ℕ, ∀ j<n, 1≤j → ((j:ℝ)+1)≤((n:ℝ)+1)/2+2 →
      ∀ z : ℂ, ‖z‖≤R →
      let p (i : ℕ) := complexModelValue n hγ hd i z
      ‖cosineRecurrenceResidual n hγ hd j z‖≤K/((j:ℝ)+1)^2*(‖p j‖+‖p (j-1)‖) := by
  obtain ⟨A,hA,hCoeff⟩ := cosine_uniform_coefficients hγ hd
  let M := A*(2*R+9)
  let K := A*M
  have hM : 0<M := by dsimp only [M]; positivity
  refine ⟨K,by dsimp only [K]; positivity,?_⟩
  intro n j hj hj₀ hRange z hz
  dsimp only
  let J := model n γ d hγ hd
  let hJ := model_irreducible (n := n) hγ hd
  let i : Fin n := ⟨j,hj⟩
  let i₀ : Fin n := ⟨j-1,by omega⟩
  let a := recurrenceLink J (j+1)
  let b := J.data.b j
  let c := recurrenceLink J j
  let p (i : ℕ) := complexModelValue n hγ hd i z
  let r := cosineRecurrenceResidual n hγ hd j z
  let x := (j:ℝ)+1
  have hx : 0<x := by dsimp only [x]; positivity
  have hj₁ : (1:ℝ)≤j := by exact_mod_cast hj₀
  have hjx : x≤2*(j:ℝ) := by dsimp only [x]; linarith only [hj₁]
  have hRange₀ : (i₀.val:ℝ)+1≤((n:ℝ)+1)/2+2 := by
    have he : i₀.val+1=j := by dsimp only [i₀]; omega
    have he' : (i₀.val:ℝ)+1=(j:ℝ) := by exact_mod_cast he
    rw [he']
    linarith only [hRange]
  have hAEntry : a=J.matrix i.castSucc i.succ := model_recurrenceLink_eq_entry hγ hd i
  have hCEntry : c=J.matrix i₀.castSucc i₀.succ := by
    have he : i₀.val+1=j := by dsimp only [i₀]; omega
    have H := model_recurrenceLink_eq_entry hγ hd i₀
    dsimp only at H
    rwa [he] at H
  have hBEntry : b=J.matrix i₀.succ i₀.succ := by
    have he : i₀.succ.val=j := by dsimp only [i₀,Fin.val_succ]; omega
    rw [model_diagonal hγ hd i₀.succ,he]
    change (if j≤n then topNode n γ d-(B n γ d j+C n γ d j)/2 else 0)=_
    rw [ite_eq_left hj.le]
  obtain ⟨hA₀,hA₁⟩ := hCoeff n i hRange
  obtain ⟨_,hCB⟩ := hCoeff n i₀ hRange₀
  have hAPos : 0<a := recurrenceLink_pos hJ hj
  have hAInv : (1:ℝ)≤A*a := by
    have h : A⁻¹≤a := hAEntry.symm ▸ hA₀
    have h' : (1:ℝ)/A≤a := by rw [one_div]; exact h
    rw [mul_comm]
    exact (div_le_iff₀ hA).mp h'
  have hAErr : |a-1/2|≤A/x^2 := by
    rw [hAEntry]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hA₁
  have hCErr : |c-1/2|+|b|≤4*A/x^2 := by
    have he : i₀.val+1=j := by dsimp only [i₀]; omega
    have he' : (i₀.val:ℝ)+1=(j:ℝ) := by exact_mod_cast he
    change |J.matrix i₀.castSucc i₀.succ-1/2|+|J.matrix i₀.succ i₀.succ|≤A/((i₀.val:ℝ)+1)^2 at hCB
    rw [←hCEntry,←hBEntry,he'] at hCB
    refine hCB.trans ?_
    have hj2 : x^2≤4*(j:ℝ)^2 := by
      have H := pow_le_pow_left₀ hx.le hjx 2
      nlinarith only [H]
    calc
      _ = (4*A)/(4*(j:ℝ)^2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hx) hj2
  have hb : |b|≤4*A/x^2 := (le_add_of_nonneg_left (abs_nonneg _)).trans hCErr
  have hc : |c-1/2|≤4*A/x^2 := (le_add_of_nonneg_right (abs_nonneg _)).trans hCErr
  have hAC : |a-c|≤5*A/x^2 := by
    rw [show a-c=(a-1/2)-(c-1/2) by ring]
    exact (abs_sub _ _).trans ((add_le_add hAErr hc).trans_eq (by ring))
  have hU : ‖((1:ℂ)-2*(a:ℂ))*z-(b:ℂ)‖≤M/x^2 := by
    have h₁ : ‖(1:ℂ)-2*(a:ℂ)‖=2*|a-1/2| := by
      rw [show (1:ℂ)-2*(a:ℂ)=((1-2*a:ℝ):ℂ) by push_cast; ring,
        Complex.norm_real,Real.norm_eq_abs,show 1-2*a= -2*(a-1/2) by ring,abs_mul,
        show |(-2:ℝ)|=2 by norm_num]
    calc
      _ ≤ ‖((1:ℂ)-2*(a:ℂ))*z‖+‖(b:ℂ)‖ := norm_sub_le _ _
      _ = (2*|a-1/2|)*‖z‖+|b| := by rw [norm_mul,h₁,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ (2*(A/x^2))*R+4*A/x^2 := add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hAErr (by norm_num)) hz (norm_nonneg _) (by positivity)) hb
      _ ≤ _ := by
        dsimp only [M]
        rw [show (2*(A/x^2))*R+4*A/x^2=A*(2*R+4)/x^2 by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA.le) (sq_nonneg _)
  have hV : ‖(a:ℂ)-(c:ℂ)‖≤M/x^2 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hAC.trans (div_le_div_of_nonneg_right (by dsimp only [M]; nlinarith only [hA,hR,mul_nonneg hA.le hR])
      (sq_nonneg _))
  have hRec : (a:ℂ)*p (j+1)+(b:ℂ)*p j+(c:ℂ)*p (j-1)=z*p j :=
    normalizedLeading_recurrence_eval J hJ (algebraMap ℝ ℂ) z hj
  have hR_eq : (a:ℂ)*r = (((1:ℂ)-2*(a:ℂ))*z-(b:ℂ))*p j+((a:ℂ)-(c:ℂ))*p (j-1) := by
    dsimp only [r,cosineRecurrenceResidual]
    linear_combination hRec
  have hBound : a*‖r‖≤M/x^2*(‖p j‖+‖p (j-1)‖) := by
    have he : a*‖r‖=‖(a:ℂ)*r‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hAPos]
    rw [he,hR_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hV (norm_nonneg _))
  change ‖r‖≤K/x^2*(‖p j‖+‖p (j-1)‖)
  calc
    _ ≤ (A*a)*‖r‖ := le_mul_of_one_le_left (norm_nonneg _) hAInv
    _ = A*(a*‖r‖) := by ring
    _ ≤ A*(M/x^2*(‖p j‖+‖p (j-1)‖)) := mul_le_mul_of_nonneg_left hBound hA.le
    _ = _ := by dsimp only [K]; ring

end
end PersymmetricExtremals.Finite.CosineModel
