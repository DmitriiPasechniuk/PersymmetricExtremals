import PersymmetricExtremals.Finite.CosineLegendreEndpointRate
import PersymmetricExtremals.Finite.CosineLegendreCanonicalHalf
import PersymmetricExtremals.Finite.CosineEnergyTransfer
import PersymmetricExtremals.Jacobi.AppendixGroundTransfer

/-!
# Assembly of Theorem A.1

The explicit comparison chain, the transfer of Proposition A.15 and the affine
prefactor give the profile of the persymmetric matrix with its printed
rate, the stronger endpoint rate and the energy.
-/

namespace PersymmetricExtremals

noncomputable section

open scoped BigOperators Interval

open Real PersymmetricExtremals.Finite.CosineModel in
theorem canonicalAssembly_affine_prefactor {β : ℝ} (hβ : -1<β) :
    ∃ C>0, ∀ n : ℕ, |(1-epsilon β n)⁻¹-1|≤C/((n:ℝ)+1)^2 := by
  let B := |1/4-β^2|
  refine ⟨B+1,by positivity,?_⟩
  intro n
  let N := shiftedSize β (n+1)
  let k := (n:ℝ)+1
  let e := epsilon β n
  have hk₁ : 1≤k := by dsimp only [k]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hk : 0<k := zero_lt_one.trans_le hk₁
  have hN : (3/4:ℝ)*k≤N := by simpa only [Nat.cast_succ] using shiftedSize_lower hβ (Nat.succ_pos n)
  have hN₀ : 0<N := (mul_pos (by norm_num : (0:ℝ)<3/4) hk).trans_le hN
  have hN₂ : (3/4:ℝ)^2*k^2≤N^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity : 0≤(3/4:ℝ)*k) hN 2
  have hN₁ : (3/4:ℝ)≤N := (show (3/4:ℝ)≤(3/4)*k by linarith only [hk₁]).trans hN
  have he : e≤1/4 := by
    have hD : 1≤4*N^2 := by
      have hd := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/4) hN₁ 2
      linarith only [hd]
    change (1/4-β^2)/(4*N^2)≤1/4
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith only [hD,sq_nonneg β])
  have hr : 0<1-e := by linarith only [he]
  have heq : (1-e)⁻¹-1=e/(1-e) := by field_simp [hr.ne']; ring
  have hAbs : |e|=B/(4*N^2) := by
    change |(1/4-β^2)/(4*N^2)|=B/(4*N^2)
    rw [abs_div,abs_of_pos (by positivity : 0<4*N^2)]
  have hDen : k^2≤4*N^2*(1-e) := by
    have hP := mul_le_mul_of_nonneg_right hN₂ (show 0≤(4:ℝ)*(1-e) by positivity)
    have hQ := mul_le_mul_of_nonneg_left (show (3/4:ℝ)≤1-e by linarith only [he])
      (show 0≤4*((3/4:ℝ)^2*k^2) by positivity)
    nlinarith only [hP,hQ,sq_nonneg k]
  change |(1-e)⁻¹-1|≤(B+1)/k^2
  rw [heq,abs_div,abs_of_pos hr,hAbs,div_div]
  exact div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hk) hDen

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel in
/-- The target/model diagonal estimate supplied by the resistance comparison. -/
def canonicalAssembly_diagonal_input {β : ℝ} (hβ : -1<β) : Prop :=
  ∃ C>0, ∀ n : ℕ, ∀ i : Fin (n+1),
    |(persymmetricJacobi β hβ n).val.green i i/(shiftedModel hβ n).green i i-1|≤C/((n:ℝ)+1)

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel in
theorem canonicalAssembly_model_diagonal_pos {β : ℝ} (hβ : -1<β)
    {n : ℕ} (i : Fin (n+1)) :
    0<(shiftedModel hβ n).green i i := by
  have hs : ∀ z ∈ spectrum ℝ (shiftedModel hβ n).matrix, z<1 := by
    rw [shiftedModel_spectrum hβ]
    rintro _ ⟨k,rfl⟩
    exact shiftedNode_lt_one hβ k
  have he := (shiftedModel hβ n).affine_posDef 1 (-1) (fun x hx => by linarith only [hs x hx])
  have hP : (1-(shiftedModel hβ n).matrix).PosDef := by
    simpa [Matrix.scalar,sub_eq_add_neg] using he
  exact hP.inv.diag_pos

open Real PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel in
def canonicalAssembly_error {β : ℝ} (hβ : -1<β) (n : ℕ) (i : Fin (n+1)) : ℝ :=
  (persymmetricJacobi β hβ n).val.green i i/
    (shiftedSize β (n+1)*legendreProfile β n i)-1

open Real PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel in
theorem canonicalAssembly_profile_equation {β : ℝ} (hβ : -1<β) (n : ℕ) (i : Fin (n+1)) :
    (persymmetricJacobi β hβ n).val.green i i =
      shiftedSize β (n+1)*legendreProfile β n i*(1+canonicalAssembly_error hβ n i) := by
  have hn := shiftedSize_pos hβ (Nat.succ_pos n)
  have hparam : legendreNode β n i/π∈Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos (legendreNode_mem hβ i).1 pi_pos,
      (div_lt_one pi_pos).2 (legendreNode_mem hβ i).2⟩
  have hp : 0<legendreProfile β n i := by
    unfold legendreProfile
    rw [Chains.SineContinuum.sineDensity_eq_phi hparam]
    exact Chains.SineJacobi.phi_pos hparam
  unfold canonicalAssembly_error
  rw [show ∀ x : ℝ, 1+(x-1)=x by intro x; ring]
  field_simp [(mul_pos hn hp).ne']

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel Real in
theorem canonicalAssembly_profile_error {β : ℝ} (hβ : -1<β)
    (hD : canonicalAssembly_diagonal_input hβ) :
    ∃ C>0, ∀ n : ℕ, ∀ i : Fin (n+1),
      |canonicalAssembly_error hβ n i|≤C/((n:ℝ)+1)+|legendreRelativeError hβ n i| := by
  obtain ⟨A,hA,hA'⟩ := hD
  obtain ⟨B,hB,hB'⟩ := canonicalAssembly_affine_prefactor hβ
  obtain ⟨H,hH,hH'⟩ := legendreRelativeError_uniform_bound hβ
  let C := (A*(1+B)+B)*(1+H)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n i
  let k := (n:ℝ)+1
  let r := (persymmetricJacobi β hβ n).val.green i i/(shiftedModel hβ n).green i i
  let s := (1-epsilon β n)⁻¹
  let t := 1+legendreRelativeError hβ n i
  have hk : 1≤k := by dsimp only [k]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hr : |r-1|≤A/k := hA' n i
  have hs : |s-1|≤B/k := (hB' n).trans (div_le_div_of_nonneg_left hB.le
    (zero_lt_one.trans_le hk) (by
      simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hk (zero_le_one.trans hk)))
  have ht : |t-1|≤H := by simpa only [t,add_sub_cancel_left] using hH' n i
  have hrS : |r*s-1|≤(A*(1+B)+B)/k := groundTransfer_mul_error hk hA.le hB.le hr hs
  have hT' : |t|≤1+H := by
    have h := abs_add_le (1:ℝ) (t-1)
    rw [abs_one,show 1+(t-1)=t by ring] at h
    exact h.trans (by linarith only [ht])
  have hform : canonicalAssembly_error hβ n i=(r*s)*t-1 := by
    have hG := canonicalAssembly_model_diagonal_pos hβ i
    have hEq : (shiftedModel hβ n).green i i=
        s*(shiftedSize β (n+1)*legendreProfile β n i*t) := by
      rw [shiftedModel_green hβ]
      change s*(betaModel hβ n).green i i=_
      rw [legendreRelativeError_equation hβ i]
    have hparam : legendreNode β n i/π∈Set.Ioo (0:ℝ) 1 :=
      ⟨div_pos (legendreNode_mem hβ i).1 pi_pos,
        (div_lt_one pi_pos).2 (legendreNode_mem hβ i).2⟩
    have hp : 0<shiftedSize β (n+1)*legendreProfile β n i :=
      mul_pos (shiftedSize_pos hβ (Nat.succ_pos n)) (by
        unfold legendreProfile
        rw [Chains.SineContinuum.sineDensity_eq_phi hparam]
        exact Chains.SineJacobi.phi_pos hparam)
    have hne : s*(shiftedSize β (n+1)*legendreProfile β n i*t)≠0 := by
      rw [← hEq]; exact hG.ne'
    have hs0 : s≠0 := left_ne_zero_of_mul hne
    have ht0 : t≠0 := right_ne_zero_of_mul (right_ne_zero_of_mul hne)
    unfold canonicalAssembly_error
    dsimp only [r]
    rw [hEq]
    field_simp
  rw [hform,show (r*s)*t-1=(r*s-1)*t+(t-1) by ring]
  calc
    _ ≤ |(r*s-1)*t|+|t-1| := abs_add_le _ _
    _ ≤ ((A*(1+B)+B)/k)*(1+H)+|legendreRelativeError hβ n i| := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg hrS hT' (abs_nonneg _) (by positivity))
        (le_of_eq (by simp only [t,add_sub_cancel_left]))
    _ = _ := by unfold C k; ring

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel Real PersymmetricExtremals.Chains.SineContinuum in
theorem canonicalAssembly_profile_rate {β : ℝ} (hβ : -1<β)
    (hD : canonicalAssembly_diagonal_input hβ) :
    ∃ C>0, ∀ n : ℕ, ∀ i : Fin (n+1), ∃ e : ℝ,
      let k := (n:ℝ)+1
      let N := shiftedSize β (n+1)
      (persymmetricJacobi β hβ n).val.green i i=N*sineDensity (legendreNode β n i/π)*(1+e) ∧
      |e|≤C*(1/k+1/((i.val:ℝ)+1)^2+1/(k-(i.val:ℝ))^2) := by
  obtain ⟨A,hA,hA'⟩ := canonicalAssembly_profile_error hβ hD
  obtain ⟨B,hB,hB'⟩ := legendreRelativeError_bound hβ
  refine ⟨A+B,by positivity,?_⟩
  intro n i
  let k := (n:ℝ)+1
  let u := 1/((i.val:ℝ)+1)^2+1/(k-(i.val:ℝ))^2
  have hk : 0<k := by dsimp only [k]; positivity
  have hlog : log k≤k := by linarith only [log_le_sub_one_of_pos hk]
  have hfrac : log k/k^2≤1/k := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hk) hk,one_mul,pow_two]
    exact mul_le_mul_of_nonneg_right hlog hk.le
  have hu : 0≤u := by dsimp only [u]; positivity
  have hB'' : |legendreRelativeError hβ n i|≤B*(1/k+u) := by
    refine (hB' n i).trans ?_
    apply mul_le_mul_of_nonneg_left _ hB.le
    unfold u
    linarith only [hfrac]
  refine ⟨canonicalAssembly_error hβ n i,canonicalAssembly_profile_equation hβ n i,?_⟩
  have h := (hA' n i).trans (add_le_add le_rfl hB'')
  change |canonicalAssembly_error hβ n i|≤(A+B)*(1/k+1/((i.val:ℝ)+1)^2+1/(k-(i.val:ℝ))^2)
  have hM := mul_nonneg hA.le hu
  have e1 : (A+B)*(1/k+1/((i.val:ℝ)+1)^2+1/(k-(i.val:ℝ))^2)=A/((n:ℝ)+1)+B*(1/k+u)+A*u := by
    dsimp only [u,k]; ring
  rw [e1]
  linarith only [h,hM]

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel Real PersymmetricExtremals.Chains.SineContinuum in
theorem canonicalAssembly_endpoint_rate {β : ℝ} (hβ : -1<β)
    (hD : canonicalAssembly_diagonal_input hβ) (d : ℕ) :
    ∃ C>0, ∀ n : ℕ, 0<n → ∀ i : Fin (n+1), (i.val≤d ∨ i.rev.val≤d) →
      ∃ e : ℝ,
      (persymmetricJacobi β hβ n).val.green i i=
        shiftedSize β (n+1)*sineDensity (legendreNode β n i/π)*(1+e) ∧
      |e|≤C/(1+log ((n:ℝ)+1)) := by
  obtain ⟨A,hA,hA'⟩ := canonicalAssembly_profile_error hβ hD
  obtain ⟨B,hB,hB'⟩ := legendreRelativeError_endpoint_bound hβ d
  refine ⟨A+B,by positivity,?_⟩
  intro n hn i hi
  refine ⟨canonicalAssembly_error hβ n i,canonicalAssembly_profile_equation hβ n i,?_⟩
  let k := (n:ℝ)+1
  have hk₁ : 1≤k := by dsimp only [k]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hk := zero_lt_one.trans_le hk₁
  have hlog : 0≤log k := log_nonneg hk₁
  have hDen : 1+log k≤k := by linarith only [log_le_sub_one_of_pos hk]
  have hA'' : A/k≤A/(1+log k) := div_le_div_of_nonneg_left hA.le (by positivity) hDen
  calc
    _ ≤ A/k+|legendreRelativeError hβ n i| := hA' n i
    _ ≤ A/(1+log k)+B/(1+log k) := add_le_add hA'' (hB' n hn i hi)
    _ = _ := by rw [add_div]

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel Real PersymmetricExtremals.Chains.SineContinuum in
theorem canonicalAssembly_site_eq (β : ℝ) {n : ℕ} (i : Fin (n+1)) :
    let N := shiftedSize β (n+1)
    legendreNode β n i/π=(((i.val:ℝ)+1)-1/2+(N-((n:ℝ)+1))/2)/N := by
  intro N
  have hv : legendreShift β=β/4+5/8 := by unfold legendreShift center betaRight; ring
  have hN := beta_size (n := n) β
  unfold legendreNode legendreStep step
  rw [hN,hv]
  have key : ∀ x : ℝ, x*(π/shiftedSize β (n+1))/π=x/shiftedSize β (n+1) := fun x => by
    rw [show x*(π/shiftedSize β (n+1))/π=x/shiftedSize β (n+1)*(π/π) by ring,
      div_self pi_ne_zero,mul_one]
  rw [key]
  congr 1
  dsimp only [N,shiftedSize,Nat.cast_succ]
  push_cast
  ring

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel Real PersymmetricExtremals.Chains.SineContinuum in
theorem canonicalAssembly_model_energy_error {β : ℝ} (hβ : -1<β) :
    ∃ C>0, ∀ n : ℕ,
      let N := shiftedSize β (n+1)
      |(shiftedModel hβ n).energy/(cSin*N^3)-1|≤C/((n:ℝ)+1) := by
  obtain ⟨A,hA,hA'⟩ := shiftedModel_energy_comparison hβ
  let Z := |(shiftedModel hβ 0).energy/(cSin*(shiftedSize β 1)^3)-1|
  let C := A/(cSin*(3/4)^3)+Z
  have hc := cSin_pos
  have hE : 0<A/(cSin*(3/4)^3) := by positivity
  refine ⟨C,add_pos_of_pos_of_nonneg hE (abs_nonneg _),?_⟩
  intro n N
  by_cases hn : n=0
  · subst n
    simpa only [Nat.cast_zero,zero_add,div_one] using (le_add_of_nonneg_left hE.le : Z≤C)
  let k := (n:ℝ)+1
  have hk₁ : 1≤k := by dsimp only [k]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hk : 0<k := zero_lt_one.trans_le hk₁
  have hN := shiftedSize_lower hβ (Nat.succ_pos n)
  push_cast at hN
  have hN₀ : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hcN : 0<cSin*N^3 := by positivity
  have hA₂ : |(shiftedModel hβ n).energy-cSin*N^3|≤A*k^2 := by
    refine (hA' n (Nat.pos_of_ne_zero hn)).trans ?_
    have hK := log_le_sub_one_of_pos hk
    have hK' : log k≤k := by linarith only [hK]
    simpa only [mul_assoc,pow_two] using mul_le_mul_of_nonneg_left hK' (mul_nonneg hA.le hk.le)
  have hCube : cSin*(3/4)^3*k^3≤cSin*N^3 := by
    have he : (3/4:ℝ)*k≤N := hN
    simpa only [mul_pow,mul_assoc] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤(3/4:ℝ)*k) he 3) hc.le
  change |(shiftedModel hβ n).energy/(cSin*N^3)-1|≤C/k
  rw [show (shiftedModel hβ n).energy/(cSin*N^3)-1 =
    ((shiftedModel hβ n).energy-cSin*N^3)/(cSin*N^3) by field_simp [hcN.ne'],
    abs_div,abs_of_pos hcN]
  calc
    _ ≤ (A*k^2)/(cSin*(3/4)^3*k^3) :=
      div_le_div₀ (by positivity) hA₂ (by positivity) hCube
    _ = (A/(cSin*(3/4)^3))/k := by field_simp
    _ ≤ C/k := div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hk.le

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel in
theorem canonicalAssembly_model_energy_pos {β : ℝ} (hβ : -1<β) (n : ℕ) :
    0<(shiftedModel hβ n).energy :=
  Finset.sum_pos (fun i _ => sq_pos_of_pos (canonicalAssembly_model_diagonal_pos hβ i)) Finset.univ_nonempty

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel Real in
theorem canonicalAssembly_energy_to_model_error {β : ℝ} (hβ : -1<β)
    (hD : canonicalAssembly_diagonal_input hβ) :
    ∃ C>0, ∀ n : ℕ,
      |(persymmetricJacobi β hβ n).val.energy/(shiftedModel hβ n).energy-1|≤C/((n:ℝ)+1) := by
  obtain ⟨A,hA,hA'⟩ := hD
  let D := A*(2+A)
  refine ⟨D,by dsimp only [D]; positivity,?_⟩
  intro n
  let k := (n:ℝ)+1
  let J := (persymmetricJacobi β hβ n).val
  let J₀ := shiftedModel hβ n
  have hk₁ : 1≤k := by dsimp only [k]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hk := zero_lt_one.trans_le hk₁
  have hE : 0<J₀.energy := canonicalAssembly_model_energy_pos hβ n
  have hComp := persymmetric_energy_transfer_of_diagonal hβ n
    (r := A/k) (div_nonneg hA.le hk.le) (by
      intro i
      let q := J.green i i/J₀.green i i-1
      let g := J₀.green i i
      have hg : 0<g := canonicalAssembly_model_diagonal_pos hβ i
      refine ⟨q,hA' n i,?_⟩
      change J.green i i=g*(1+(J.green i i/g-1))
      rw [show 1+(J.green i i/g-1)=J.green i i/g by ring]
      field_simp [hg.ne'])
  have hRate : (A/k)*(2+A/k)≤D/k := by
    calc
      _ ≤ (A/k)*(2+A) := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (div_le_self hA.le hk₁)) (by positivity)
      _ = _ := by dsimp only [D]; ring
  have hDiff : |J.energy-J₀.energy|≤(D/k)*J₀.energy :=
    hComp.trans (mul_le_mul_of_nonneg_right hRate hE.le)
  change |J.energy/J₀.energy-1|≤D/k
  rw [show J.energy/J₀.energy-1=(J.energy-J₀.energy)/J₀.energy by
      rw [sub_div,div_self hE.ne'],
    abs_div,abs_of_pos hE]
  exact (div_le_iff₀ hE).mpr hDiff

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel Real PersymmetricExtremals.Chains.SineContinuum in
theorem canonicalAssembly_energy_error {β : ℝ} (hβ : -1<β)
    (hD : canonicalAssembly_diagonal_input hβ) :
    ∃ C>0, ∀ n : ℕ,
      let N := shiftedSize β (n+1)
      |(persymmetricJacobi β hβ n).val.energy/(cSin*N^3)-1|≤C/((n:ℝ)+1) := by
  obtain ⟨A,hA,hA'⟩ := canonicalAssembly_energy_to_model_error hβ hD
  obtain ⟨B,hB,hB'⟩ := canonicalAssembly_model_energy_error hβ
  refine ⟨A*(1+B)+B,by positivity,?_⟩
  intro n N
  let k := (n:ℝ)+1
  let R := cSin*N^3
  let J := (persymmetricJacobi β hβ n).val
  let J₀ := shiftedModel hβ n
  have hk : 1≤k := by dsimp only [k]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hE : 0<J₀.energy := canonicalAssembly_model_energy_pos hβ n
  have hc := cSin_pos
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hR : 0<R := by dsimp only [R]; positivity
  change |J.energy/R-1|≤(A*(1+B)+B)/k
  rw [(show J.energy/R=(J.energy/J₀.energy)*(J₀.energy/R) by field_simp [hE.ne',hR.ne'])]
  exact groundTransfer_mul_error hk hA.le hB.le (hA' n) (hB' n)

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel in
theorem canonicalAssembly_actual_diagonal {β : ℝ} (hβ : -1<β) :
    canonicalAssembly_diagonal_input hβ :=
  appendix_green_transfer hβ

end

end PersymmetricExtremals
