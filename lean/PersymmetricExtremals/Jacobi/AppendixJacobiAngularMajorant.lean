import PersymmetricExtremals.Jacobi.AppendixAngularMajorant
import PersymmetricExtremals.Jacobi.AppendixSamplingWeights

namespace PersymmetricExtremals

open Polynomial Real Set
noncomputable section

private theorem pow_rpow_real {x a : ℝ} (hx : 0≤x) (r : ℕ) :
    (x^a)^r=x^(a*(r:ℝ)) := by
  rw [rpow_mul hx,Real.rpow_natCast]

/-- The positive polynomial of degree at most (N/4) in the Jacobi-node proof. -/
theorem appendix_jacobi_angular_majorant (β : ℝ) (r : ℕ) (hr : 0<r) (hrB : β-1/2<(r:ℝ)) :
    ∃ u U c C : ℝ, 0<u ∧ 0<U ∧ 0<c ∧ 0<C ∧
      ∀ N : ℕ, 8*r≤N →
        let j := N/(4*r)
        let a := 1/(r:ℝ)
        let b := (1/2-β)/(r:ℝ)
        ∃ q : ℝ[X], q.natDegree≤j ∧
          (∀ x∈Icc (-1:ℝ) 1, 0≤q.eval x) ∧
          (∀ t : ℝ, u*appendixAngularAverage a b j t≤q.eval (cos t) ∧
            q.eval (cos t)≤U*appendixAngularAverage a b j t) ∧
          (q^r).natDegree≤N/4 ∧
          ∀ t : ℝ, |t|≤π →
            let V := (|t|+1/(N:ℝ))*(π-|t|+1/(N:ℝ))^(1/2-β)
            c*V≤(q^r).eval (cos t) ∧ (q^r).eval (cos t)≤C*V := by
  have hr₁ : (1:ℝ)≤r := by exact_mod_cast hr
  have hr₀ : 0<(r:ℝ) := zero_lt_one.trans_le hr₁
  let a := 1/(r:ℝ)
  let b := (1/2-β)/(r:ℝ)
  have ha : -1<a := (by norm_num : (-1:ℝ)<0).trans (one_div_pos.mpr hr₀)
  have hb : -1<b := (lt_div_iff₀ hr₀).mpr (by linarith only [hrB])
  obtain ⟨a₀,a₁,ha₀,ha₁,hApprox⟩ := appendix_angular_polynomial_majorant ha hb
  obtain ⟨b₀,b₁,hb₀,hb₁,hAverage⟩ := appendix_jacobi_weight_average ha hb
  let s := 1/2-β
  let D := (8:ℝ)*(r:ℝ)
  have hD : 0<D := by dsimp only [D]; positivity
  let k := min 1 (D^s)
  let K := max 1 (D^s)
  have hk : 0<k := lt_min zero_lt_one (rpow_pos_of_pos hD _)
  have hK : 0<K := zero_lt_one.trans_le (le_max_left _ _)
  let c := (a₀*b₀)^r*k
  let C := (a₁*b₁)^r*D*K
  have hc : 0<c := by dsimp only [c]; positivity
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨a₀,a₁,c,C,ha₀,ha₁,hc,hC,?_⟩
  intro N hN
  let j := N/(4*r)
  let N' := (N:ℝ)
  let J := (j:ℝ)
  have hN' : 0<N' := by
    have H : 0<N := (Nat.mul_pos (by decide) hr).trans_le hN
    dsimp only [N']
    exact_mod_cast H
  have hj : 2≤j := by
    have hP : 0<4*r := Nat.mul_pos (by decide) hr
    apply (Nat.le_div_iff_mul_le hP).mpr
    omega
  have hJ : 0<J := by dsimp only [J]; exact_mod_cast zero_lt_two.trans_le hj
  have hJN : j≤N := Nat.div_le_self _ _
  have hMul : N≤8*r*j := by
    have hP : 0<4*r := Nat.mul_pos (by decide) hr
    have hDiv := Nat.mod_add_div N (4*r)
    have hRem := Nat.mod_lt N hP
    have h2 : 4*r≤(4*r)*j := Nat.le_mul_of_pos_right _ (zero_lt_two.trans_le hj)
    have hEq : 8*r*j=2*((4*r)*j) := by ring
    change N % (4*r)+4*r*j=N at hDiv
    rw [hEq]
    omega
  have hloD : 1/N'≤1/J := div_le_div_of_nonneg_left zero_le_one hJ (by dsimp only [J,N']; exact_mod_cast hJN)
  have hupD : 1/J≤D*(1/N') := by
    apply (div_le_iff₀ hJ).mpr
    have h : N'≤D*J := by dsimp only [D,N',J]; exact_mod_cast hMul
    have H : (1:ℝ)≤(D*J)/N' := (le_div_iff₀ hN').mpr (by simpa only [one_mul] using h)
    exact H.trans_eq (by ring)
  obtain ⟨q,hq,hPos,hComp⟩ := hApprox j hj
  have hDegree : (q^r).natDegree≤N/4 := by
    rw [natDegree_pow]
    have hP := Nat.mul_le_mul_left r hq
    refine hP.trans ?_
    apply (Nat.le_div_iff_mul_le (by decide : 0<(4:ℕ))).mpr
    have h := Nat.div_mul_le_self N (4*r)
    change j*(4*r)≤N at h
    exact (show r*j*4=j*(4*r) by ring).le.trans h
  refine ⟨q,hq,hPos,hComp,hDegree,?_⟩
  intro t ht
  let x := |t|+1/N'
  let y := π-|t|+1/N'
  let x' := |t|+1/J
  let y' := π-|t|+1/J
  have hx : 0<x := add_pos_of_nonneg_of_pos (abs_nonneg _) (one_div_pos.mpr hN')
  have hy : 0<y := add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht) (one_div_pos.mpr hN')
  have hx' : 0<x' := add_pos_of_nonneg_of_pos (abs_nonneg _) (one_div_pos.mpr hJ)
  have hy' : 0<y' := add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht) (one_div_pos.mpr hJ)
  have hD₁ : 1≤D := by dsimp only [D]; nlinarith only [hr₁]
  have hLx : x≤x' := add_le_add_right hloD _
  have hLy : y≤y' := add_le_add_right hloD _
  have hUx : x'≤D*x := by
    dsimp only [x',x]
    have h := le_mul_of_one_le_left (abs_nonneg t) hD₁
    linarith only [h,hupD]
  have hUy : y'≤D*y := by
    dsimp only [y',y]
    have h := le_mul_of_one_le_left (sub_nonneg.mpr ht) hD₁
    linarith only [h,hupD]
  obtain ⟨hL,hU⟩ := hComp t
  obtain ⟨hv₀,hv₁⟩ := hAverage j hj t ht
  have hV : 0<x'^a*y'^b := mul_pos (rpow_pos_of_pos hx' _) (rpow_pos_of_pos hy' _)
  have hq₀ : 0≤q.eval (cos t) := hPos _ ⟨neg_one_le_cos _,cos_le_one _⟩
  have hh₀ : (a₀*b₀)*(x'^a*y'^b)≤q.eval (cos t) :=
    ((mul_le_mul_of_nonneg_left hv₀ ha₀.le).trans hL).trans_eq' (by ring)
  have hh₁ : q.eval (cos t)≤(a₁*b₁)*(x'^a*y'^b) :=
    (hU.trans (mul_le_mul_of_nonneg_left hv₁ ha₁.le)).trans_eq (by ring)
  have hPower : (x'^a*y'^b)^r=x'*y'^s := by
    rw [mul_pow,pow_rpow_real hx'.le,pow_rpow_real hy'.le]
    have ha' : a*(r:ℝ)=1 := by dsimp only [a]; field_simp [hr₀.ne']
    have hb' : b*(r:ℝ)=s := by dsimp only [b,s]; field_simp [hr₀.ne']
    rw [ha',hb',rpow_one]
  have hLow : (a₀*b₀)^r*(x'*y'^s)≤(q^r).eval (cos t) := by
    have h := pow_le_pow_left₀ (by positivity : 0≤(a₀*b₀)*(x'^a*y'^b)) hh₀ r
    rw [mul_pow,hPower] at h
    rwa [eval_pow]
  have hUp : (q^r).eval (cos t)≤(a₁*b₁)^r*(x'*y'^s) := by
    have h := pow_le_pow_left₀ hq₀ hh₁ r
    rw [mul_pow,hPower] at h
    rwa [eval_pow]
  obtain ⟨hY₀,hY₁⟩ := positive_power_comparison hy zero_lt_one
    (by rwa [one_mul]) hUy s
  rw [one_rpow] at hY₀ hY₁
  have hProfile₀ : k*(x*y^s)≤x'*y'^s :=
    (mul_le_mul hLx hY₀ (by positivity) hx'.le).trans_eq' (by ring)
  have hProfile₁ : x'*y'^s≤D*K*(x*y^s) :=
    (mul_le_mul hUx hY₁ (by positivity) (by positivity)).trans_eq (by ring)
  change c*(x*y^s)≤(q^r).eval (cos t) ∧ (q^r).eval (cos t)≤C*(x*y^s)
  exact ⟨((mul_le_mul_of_nonneg_left hProfile₀ (by positivity)).trans hLow).trans_eq' (by dsimp only [c]; ring),
    (hUp.trans (mul_le_mul_of_nonneg_left hProfile₁ (by positivity))).trans_eq (by dsimp only [C]; ring)⟩

private theorem sqrt_one_sub_cos_bound {t : ℝ} (ht : 0≤t) (hπ : t≤π) :
    t/π≤sqrt (1-cos t) ∧ sqrt (1-cos t)≤t := by
  have hs := mul_le_sin (show 0≤t/2 by linarith only [ht]) (show t/2≤π/2 by linarith only [hπ])
  rw [show 2/π*(t/2)=t/π by ring] at hs
  have hs₀ := (div_nonneg ht pi_pos.le).trans hs
  have hs₁ := sin_le (show 0≤t/2 by linarith only [ht])
  have hcos := cos_two_mul' (t/2)
  rw [show 2*(t/2)=t by ring] at hcos
  have hsquare : (sqrt (1-cos t))^2=2*(sin (t/2))^2 := by
    rw [sq_sqrt (sub_nonneg.mpr (cos_le_one _))]
    linarith only [hcos,sin_sq_add_cos_sq (t/2)]
  have hlow := pow_le_pow_left₀ (div_nonneg ht pi_pos.le) hs 2
  have hup := pow_le_pow_left₀ hs₀ hs₁ 2
  constructor
  · by_contra! h
    have H := pow_lt_pow_left₀ h (sqrt_nonneg _) (by decide : (2:ℕ)≠0)
    nlinarith only [hlow,H,hsquare,sq_nonneg (sin (t/2))]
  · by_contra! h
    have H := pow_lt_pow_left₀ h ht (by decide : (2:ℕ)≠0)
    nlinarith only [hup,H,hsquare,sq_nonneg t]

/-- The angular majorant yields the printed pointwise lower bound on the clipped interval. -/
theorem appendix_jacobi_majorant_clipped (β : ℝ) :
    ∃ A : ℝ, 0<A ∧ ∀ N : ℕ, 0<N → ∀ Q : ℝ[X], ∀ c : ℝ, 0<c →
      (∀ t : ℝ, |t|≤π →
        c*((|t|+1/(N:ℝ))*(π-|t|+1/(N:ℝ))^(1/2-β))≤Q.eval (cos t)) →
      ∀ x∈Ioo (-1:ℝ) 1, 1/(N:ℝ)^2≤1+x →
        (A*c)*(1+x)^(β/2+1/4)≤Q.eval x*((1-x)^(-1/2:ℝ)*(1+x)^β) := by
  let s := 1/2-β
  let A := min 1 ((π+1)^s)
  have hA : 0<A := lt_min zero_lt_one (rpow_pos_of_pos (by positivity) _)
  refine ⟨A,hA,?_⟩
  intro N hN Q c hc hQ x hx hclip
  let t := arccos x
  let v := π-t
  let y := sqrt (1+x)
  let z := sqrt (1-x)
  let d := 1/(N:ℝ)
  have ht := arccos_nonneg x
  have hπ := arccos_le_pi x
  have htx : cos t=x := cos_arccos hx.1.le hx.2.le
  have hv := sub_nonneg.mpr hπ
  have hvπ := sub_le_self π ht
  have hy₀ : 0<1+x := by linarith only [hx.1]
  have hz₀ : 0<1-x := sub_pos.mpr hx.2
  have hy : 0<y := sqrt_pos.mpr hy₀
  have hz : 0<z := sqrt_pos.mpr hz₀
  have hd : 0<d := one_div_pos.mpr (by exact_mod_cast hN)
  have hvx : cos v= -x := by rw [show v=π-t from rfl,cos_pi_sub,htx]
  obtain ⟨_,hZ⟩ := sqrt_one_sub_cos_bound ht hπ
  rw [htx] at hZ
  obtain ⟨hV,hY⟩ := sqrt_one_sub_cos_bound hv hvπ
  rw [hvx,sub_neg_eq_add] at hV hY
  have hD : d≤y := by
    by_contra! h
    have H := pow_lt_pow_left₀ h hy.le (by decide : (2:ℕ)≠0)
    rw [show y^2=1+x from sq_sqrt hy₀.le,show d^2=1/(N:ℝ)^2 by dsimp only [d]; ring] at H
    exact (not_lt_of_ge hclip) H
  have hVy : v≤π*y := by
    have H := (div_le_iff₀ pi_pos).mp hV
    exact H.trans_eq (mul_comm _ _)
  have hD₀ : 1*y≤v+d := by rw [one_mul]; exact hY.trans (le_add_of_nonneg_right hd.le)
  have hD₁ : v+d≤(π+1)*y := by nlinarith only [hVy,hD]
  have hA' := (positive_power_comparison hy zero_lt_one hD₀ hD₁ s).1
  rw [one_rpow] at hA'
  have hQ' := hQ t (by rwa [abs_of_nonneg ht])
  rw [htx,abs_of_nonneg ht] at hQ'
  have hq : (c*A)*(z*y^s)≤Q.eval x := by
    calc
      _ = c*(z*(A*y^s)) := by ring
      _ ≤ c*((t+d)*(v+d)^s) := mul_le_mul_of_nonneg_left
          (mul_le_mul (hZ.trans (le_add_of_nonneg_right hd.le)) hA' (by positivity) (by positivity)) hc.le
      _ ≤ _ := hQ'
  have hweight : z*((1-x)^(-1/2:ℝ)*(1+x)^β)=(1+x)^β := by
    dsimp only [z]
    rw [sqrt_eq_rpow,show (-1/2:ℝ)= -(1/2) by ring,rpow_neg hz₀.le]
    have H := rpow_pos_of_pos hz₀ (1/2)
    field_simp [H.ne']
  have hexp : y^s*(1+x)^β=(1+x)^(β/2+1/4) := by
    dsimp only [y,s]
    rw [sqrt_eq_rpow,← rpow_mul hy₀.le,← rpow_add hy₀]
    congr 1
    ring
  calc
    _ = (c*A)*(y^s*(1+x)^β) := by rw [hexp]; ring
    _ = ((c*A)*(z*y^s))*((1-x)^(-1/2:ℝ)*(1+x)^β) := by
      rw [show (c*A*(z*y^s))*((1-x)^(-1/2:ℝ)*(1+x)^β)=
        (c*A)*(y^s*(z*((1-x)^(-1/2:ℝ)*(1+x)^β))) by ring,hweight]
    _ ≤ _ := mul_le_mul_of_nonneg_right hq (by positivity)

end
end PersymmetricExtremals
