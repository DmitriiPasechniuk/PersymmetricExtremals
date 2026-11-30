import PersymmetricExtremals.Finite.CosineCoefficientAngles

namespace PersymmetricExtremals.Finite.CosineModel

open Real
noncomputable section

variable {γ d : ℝ}

private theorem sine_scaled_bounds (hγ : 0<γ) (hd : 0<d) (R : ℝ) :
    ∃ n₀ : ℕ, ∀ n≥n₀, ∀ r>0, r≤R →
      r/π≤sine n γ d r/step n γ d ∧ sine n γ d r/step n γ d≤r := by
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (2*R)
  refine ⟨n₀,?_⟩
  intro n hn r hr hR
  let h := step n γ d
  have hp : 0<h := step_pos hγ hd
  have hn' : (n₀:ℝ)≤n := by exact_mod_cast hn
  have hrN : r≤(2/3)*size n γ d := by
    have hN : 0≤(n:ℝ) := by positivity
    unfold size
    linarith only [hn₀,hn',hR,hγ,hd,hN]
  have hrh : r*h≤2*π/3 := by
    calc
      _ ≤ (2/3*size n γ d)*h := mul_le_mul_of_nonneg_right hrN hp.le
      _ = _ := by rw [mul_assoc,size_mul_step hγ hd]; ring
  change r/π≤sin (r*h)/h ∧ sin (r*h)/h≤r
  constructor
  · apply (le_div_iff₀ hp).mpr
    rw [show r/π*h=r*h/π by ring]
    exact sine_lower_two_thirds (by positivity) hrh
  · exact (div_le_iff₀ hp).mpr (sin_le (show 0≤r*h by positivity))

private theorem sine_product_ratio_bounds {n : ℕ} (hγ : 0<γ) (hd : 0<d) (R : ℝ)
    (hS : ∀ r>0, r≤R → r/π≤sine n γ d r/step n γ d ∧ sine n γ d r/step n γ d≤r)
    {p q r s : ℝ} (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s)
    (hpR : p≤R) (hqR : q≤R) (hrR : r≤R) (hsR : s≤R) :
    let S := sine n γ d
    p*q/(π^2*r*s)≤S p*S q/(S r*S s) ∧ S p*S q/(S r*S s)≤π^2*p*q/(r*s) := by
  dsimp only
  let h := step n γ d
  let S := sine n γ d
  let g (x : ℝ) := S x/h
  have hstep : 0<h := step_pos hγ hd
  have hp' := hS p hp hpR
  have hq' := hS q hq hqR
  have hr' := hS r hr hrR
  have hs' := hS s hs hsR
  have hg (x : ℝ) (hx : 0<x) (hxR : x≤R) : 0<g x := (div_pos hx pi_pos).trans_le (hS x hx hxR).1
  have hScaled : S p*S q/(S r*S s)=g p*g q/(g r*g s) := by
    dsimp only [g]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    field_simp [hstep.ne']
  change p*q/(π^2*r*s)≤S p*S q/(S r*S s) ∧ S p*S q/(S r*S s)≤π^2*p*q/(r*s)
  rw [hScaled]
  have hpqL : (p/π)*(q/π)≤g p*g q :=
    mul_le_mul hp'.1 hq'.1 (by positivity) (hg p hp hpR).le
  have hpqU : g p*g q≤p*q := mul_le_mul hp'.2 hq'.2 (hg q hq hqR).le hp.le
  have hrsL : (r/π)*(s/π)≤g r*g s :=
    mul_le_mul hr'.1 hs'.1 (by positivity) (hg r hr hrR).le
  have hrsU : g r*g s≤r*s := mul_le_mul hr'.2 hs'.2 (hg s hs hsR).le hr.le
  constructor
  · calc
      _ = ((p/π)*(q/π))/(r*s) := by ring
      _ ≤ (g p*g q)/(r*s) := div_le_div_of_nonneg_right hpqL (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (hg p hp hpR).le (hg q hq hqR).le)
        (mul_pos (hg r hr hrR) (hg s hs hsR)) hrsU
  · calc
      _ ≤ (p*q)/(g r*g s) := div_le_div_of_nonneg_right hpqU (mul_pos (hg r hr hrR) (hg s hs hsR)).le
      _ ≤ (p*q)/((r/π)*(s/π)) := div_le_div_of_nonneg_left (by positivity) (by positivity) hrsL
      _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring

/-- Uniform bounds on the first link for all sufficiently large dimensions. -/
theorem cosine_first_link_bounds (hγ : 0<γ) (hd : 0<d) :
    ∃ c A : ℝ, 0<c ∧ 0<A ∧ ∃ n₀ : ℕ,
      ∀ n≥n₀, ∀ j : Fin n, j.val=0 →
      c≤(model n γ d hγ hd).matrix j.castSucc j.succ ∧
      |(model n γ d hγ hd).matrix j.castSucc j.succ-1/2|≤A := by
  let R := γ+d+2
  let v := center γ d
  let b := (γ+1/2)*(2*v)/(v*(v+1/2))
  let c := (d+1/2)/((v+1/2)*(v+1))
  have hv : 0<v := by dsimp only [v,center]; positivity
  have hb : 0<b := by dsimp only [b]; positivity
  have hc : 0<c := by dsimp only [c]; positivity
  obtain ⟨n₀,h⟩ := sine_scaled_bounds hγ hd R
  refine ⟨sqrt ((b/π^2)*(c/π^2))/2,1/2+sqrt ((π^2*b)*(π^2*c))/2,
    by positivity,by positivity,n₀,?_⟩
  intro n hn j hj
  rw [model_upper hγ hd j,hj,Nat.zero_add]
  let S := sine n γ d
  have hpB : b/π^2≤B n γ d 0 ∧ B n γ d 0≤π^2*b := by
    obtain ⟨hl,hu⟩ := sine_product_ratio_bounds hγ hd R (h n hn)
      (p := γ+1/2) (q := 2*v) (r := v) (s := v+1/2)
      (by positivity) (by positivity) hv (by positivity)
      (by dsimp only [R]; linarith only [hd])
      (by dsimp only [R,v,center]; linarith)
      (by dsimp only [R,v,center]; linarith only [hγ,hd])
      (by dsimp only [R,v,center]; linarith only [hγ,hd])
    have H : B n γ d 0=S (γ+1/2)*S (2*v)/(S v*S (v+1/2)) := by
      unfold B
      simp only [Nat.cast_zero,zero_add,S,v]
    rw [H]
    have hLower : b/π^2=(γ+1/2)*(2*v)/(π^2*v*(v+1/2)) := by
      dsimp only [b]
      rw [div_div,show v*(v+1/2)*π^2=π^2*v*(v+1/2) by ring]
    exact ⟨hLower.le.trans hl,
      hu.trans_eq (show π^2*(γ+1/2)*(2*v)/(v*(v+1/2))=π^2*b by dsimp only [b]; ring)⟩
  have hpC : c/π^2≤C n γ d 1 ∧ C n γ d 1≤π^2*c := by
    obtain ⟨hl,hu⟩ := sine_product_ratio_bounds hγ hd R (h n hn)
      (p := (1:ℝ)) (q := d+1/2) (r := v+1/2) (s := v+1)
      (by norm_num) (by positivity) (by positivity) (by positivity)
      (by dsimp only [R]; linarith only [hγ,hd])
      (by dsimp only [R]; linarith only [hγ])
      (by dsimp only [R,v,center]; linarith only [hγ,hd])
      (by dsimp only [R,v,center]; linarith only [hγ,hd])
    have H : C n γ d 1=S 1*S (d+1/2)/(S (v+1/2)*S (v+1)) := by
      unfold C
      rw [Nat.cast_one]
      change S 1*S (1+d-1/2)/(S (1+v-1/2)*S (1+v))=_
      rw [show 1+d-1/2=d+1/2 by ring,show 1+v-1/2=v+1/2 by ring,add_comm 1 v]
    rw [H]
    have hLower : c/π^2=(1:ℝ)*(d+1/2)/(π^2*(v+1/2)*(v+1)) := by
      dsimp only [c]
      rw [div_div,one_mul,show (v+1/2)*(v+1)*π^2=π^2*(v+1/2)*(v+1) by ring]
    exact ⟨hLower.le.trans hl,
      hu.trans_eq (show π^2*(1:ℝ)*(d+1/2)/((v+1/2)*(v+1))=π^2*c by dsimp only [c]; ring)⟩
  have hB₀ : 0≤B n γ d 0 := (by positivity : 0≤b/π^2).trans hpB.1
  have hC₁ : 0≤C n γ d 1 := (by positivity : 0≤c/π^2).trans hpC.1
  refine ⟨div_le_div_of_nonneg_right (sqrt_le_sqrt
    (mul_le_mul hpB.1 hpC.1 (by positivity) hB₀)) (by norm_num),?_⟩
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0≤sqrt (B n γ d 0*C n γ d 1)/2),abs_of_pos (by norm_num : (0:ℝ)<1/2),
    add_comm (sqrt (B n γ d 0*C n γ d 1)/2)]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (sqrt_le_sqrt (mul_le_mul hpB.2 hpC.2 hC₁ (mul_nonneg (sq_nonneg _) hb.le))) (by norm_num))

end
end PersymmetricExtremals.Finite.CosineModel
