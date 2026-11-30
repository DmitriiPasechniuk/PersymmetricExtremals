import PersymmetricExtremals.Chains.SineContinuum.CuspTriangleData

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter MeasureTheory Set Asymptotics
open scoped Real Topology Interval

noncomputable section

/-- The ideal arc from zero to one quarter, with its two endpoints omitted. -/
def cuspTriangleArc : Set ℂ :=
  {z | 0 < z.im ∧ (z.re-1/8)^2+z.im^2=(1/8)^2}

/-- Both inclusions of the upper semicircle parametrization. -/
theorem cuspTriangleArc_eq :
    (cuspGamma ∘ cuspImaginary) '' Ioi (0:ℝ) = cuspTriangleArc := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact cuspGamma_imaginary_semicircle y hy
  · intro hz
    change 0 < z.im ∧ (z.re-1/8)^2+z.im^2=(1/8)^2 at hz
    obtain ⟨hy,hcircle⟩ := hz
    let c := 1-4*z.re
    have hc : 0 < c := by
      by_contra! hc
      have hx : 1/4 ≤ z.re := by dsimp only [c] at hc; linarith
      nlinarith [sq_pos_of_pos hy,
        mul_nonneg (sub_nonneg.mpr hx) (show 0≤z.re by linarith)]
    refine ⟨z.im/c, div_pos hy hc, ?_⟩
    obtain ⟨hre,him⟩ := cuspGamma_imaginary_coordinates (z.im/c)
    have hd : 16*(z.im/c)^2+1=1/c := by
      field_simp [hc.ne']
      dsimp only [c]
      nlinarith
    apply Complex.ext
    · change (cuspGamma (cuspImaginary (z.im/c))).re = z.re
      rw [hre,hd]
      field_simp [hc.ne']
      dsimp only [c]
      nlinarith
    · change (cuspGamma (cuspImaginary (z.im/c))).im = z.im
      rw [him,hd]
      field_simp [hc.ne']

/-- The horizontal segment representing the short side at the cusp zero. -/
def cuspTriangleFrickeSide (Y : ℝ) : ℂ :=
  ∫ x in (-1:ℝ)..0,
    let z := (x:ℂ)+cuspImaginary Y
    cuspTriangleMinus (cuspFrickeMap 4 z) * (1/(4*z^2))

/-- The horizontal segment representing the short side at the cusp one quarter. -/
def cuspTriangleGammaSide (Y : ℝ) : ℂ :=
  ∫ x in (-1/4:ℝ)..0,
    let z := (x:ℂ)+cuspImaginary Y
    cuspTriangleMinus (cuspGamma z)*((4*z+1)^2)⁻¹

private theorem cuspTriangle_strip (X Y : ℝ) (hX : |X|≤1) (hY : 1≤Y) :
    ‖(X:ℂ)+cuspImaginary Y‖ ≤ 2*Y := by
  have h := norm_add_le (X:ℂ) (cuspImaginary Y)
  rw [norm_real,Real.norm_eq_abs,cuspImaginary,norm_mul,norm_I,norm_real,
    Real.norm_eq_abs,one_mul,abs_of_nonneg (by linarith : 0≤Y)] at h
  change ‖(X:ℂ)+I*(Y:ℂ)‖ ≤ 2*Y
  linarith

private theorem cuspTriangle_strip_shift (a : ℂ) (ha : ‖a‖≤1)
    (X Y : ℝ) (hX : |X|≤1) (hY : 1≤Y) :
    ‖((X:ℂ)+cuspImaginary Y)+a‖ ≤ 3*Y := by
  have h := (norm_add_le ((X:ℂ)+cuspImaginary Y) a).trans
    (add_le_add (cuspTriangle_strip X Y hX hY) ha)
  linarith

theorem cuspTriangle_shortsides_decay :
    cuspTriangleFrickeSide =O[atTop] (fun Y : ℝ => Y^6*Real.exp (-2*π*Y)) ∧
    cuspTriangleGammaSide =O[atTop] (fun Y : ℝ => Y^6*Real.exp (-2*π*Y)) := by
  obtain ⟨C,hC,hG⟩ := cuspG_uniform_decay
  have hW (X Y : ℝ) (hY : 1≤Y) :
      ‖cuspG ((X:ℂ)+cuspImaginary Y)‖ ≤ C*Real.exp (-2*π*Y) := by
    have h := hG ((X:ℂ)+cuspImaginary Y) (by simp; linarith)
    simpa only [add_im,ofReal_im,cuspImaginary_im,zero_add] using h
  have hbound (X Y : ℝ) (hX : |X|≤1) (hY : 1≤Y) :
      let z := (X:ℂ)+cuspImaginary Y
      ‖-cuspG z*z^2*(1+z)^2‖ ≤ (36*C)*Y^4*Real.exp (-2*π*Y) := by
    dsimp only
    rw [norm_mul,norm_mul,norm_neg,norm_pow,norm_pow]
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (cuspTriangle_strip X Y hX hY) 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _)
      (cuspTriangle_strip_shift 1 (by simp) X Y hX hY) 2
    rw [add_comm (1:ℂ)]
    calc
      _ ≤ (C*Real.exp (-2*π*Y))*(2*Y)^2*(3*Y)^2 :=
        mul_le_mul (mul_le_mul (hW X Y hY) h₁ (by positivity) (by positivity))
          h₂ (by positivity) (by positivity)
      _ = _ := by ring
  have hbound' (X Y : ℝ) (hX : |X|≤1) (hY : 1≤Y) :
      ‖cuspTrianglePlus ((X:ℂ)+cuspImaginary Y)‖ ≤ (9*C)*Y^2*Real.exp (-2*π*Y) := by
    rw [cuspTrianglePlus,norm_mul,norm_pow]
    have ha : ‖(1/4:ℂ)‖≤1 := by rw [norm_div]; norm_num
    calc
      _ ≤ (C*Real.exp (-2*π*Y))*(3*Y)^2 :=
        mul_le_mul (hW X Y hY)
          (pow_le_pow_left₀ (norm_nonneg _) (cuspTriangle_strip_shift _ ha X Y hX hY) 2)
          (by positivity) (by positivity)
      _ = _ := by ring
  have hpow (Y : ℝ) (hY : 1≤Y) (k : ℕ) (hk : k≤6) : Y^k≤Y^6 :=
    pow_le_pow_right₀ hY hk
  constructor
  · apply IsBigO.of_bound (36*C)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with Y hY
    have hb : ‖cuspTriangleFrickeSide Y‖ ≤
        ((36*C)*Y^4*Real.exp (-2*π*Y))*|0-(-1 : ℝ)| := by
      unfold cuspTriangleFrickeSide
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro X hX
      rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hX
      dsimp only
      rw [cuspTriangle_fricke_pullback (by simp; linarith)]
      exact hbound X Y (abs_le.mpr ⟨hX.1.le,hX.2.trans zero_le_one⟩) hY
    rw [show |0-(-1 : ℝ)|=1 by norm_num,mul_one] at hb
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [mul_assoc] at hb
    exact hb.trans <| mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hpow Y hY 4 (by decide)) (Real.exp_pos _).le) (by positivity)
  · apply IsBigO.of_bound (9*C/4)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with Y hY
    have hb : ‖cuspTriangleGammaSide Y‖ ≤
        ((9*C)*Y^2*Real.exp (-2*π*Y))*|0-(-1/4 : ℝ)| := by
      unfold cuspTriangleGammaSide
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro X hX
      rw [uIoc_of_le (by norm_num : (-1/4:ℝ) ≤ 0)] at hX
      dsimp only
      rw [cuspTriangle_circular_pullback (by simp; linarith)]
      exact hbound' X Y (abs_le.mpr ⟨(by norm_num : (-1:ℝ)≤-1/4).trans hX.1.le,
        hX.2.trans zero_le_one⟩) hY
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ ≤ ((9*C)*Y^2*Real.exp (-2*π*Y))*|0-(-1/4:ℝ)| := hb
      _ = (9*C/4)*(Y^2*Real.exp (-2*π*Y)) := by norm_num; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hpow Y hY 2 (by decide)) (Real.exp_pos _).le) (by positivity)

end
end PersymmetricExtremals.Chains.SineContinuum
