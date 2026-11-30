import PersymmetricExtremals.Chains.SineContinuum.NormalProfileWeights
import PersymmetricExtremals.Chains.SineContinuum.PeriodEnclosures

/-! First four period enclosures imply the printed strict first-slope bounds. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real

theorem profileKappa_first_three :
    profileKappa 1 = (8/9:ℝ)^2 ∧ profileKappa 2 = (24/25:ℝ)^2 ∧
      profileKappa 3 = (48/49:ℝ)^2 := by
  norm_num [profileKappa,profileFrequency]

theorem profileOmega_first_differences :
    profileOmega 2-profileOmega 1 = π*(profileXi 1/27-27*profileXi 2/625) ∧
    profileOmega 3-profileOmega 2 = π*(27*profileXi 2/625-108*profileXi 3/2401) := by
  obtain ⟨h1,h2,h3⟩ := profileKappa_first_three
  unfold profileOmega
  rw [h1,h2,h3]
  constructor <;> ring

theorem profileOmega_first_bounds_of_enclosures
    (h1 : |π*profileXi 1-(-264/100)| ≤ 1/200)
    (h2 : |π*profileXi 2-(-311/100)| ≤ 1/200)
    (h3 : |π*profileXi 3-(-306/100)| ≤ 1/200) :
    (1/30 < profileOmega 2-profileOmega 1 ∧ profileOmega 2-profileOmega 1 < 19/500) ∧
    (1/400 < profileOmega 3-profileOmega 2 ∧ profileOmega 3-profileOmega 2 < 1/250) := by
  rw [abs_le] at h1 h2 h3
  rw [profileOmega_first_differences.1,profileOmega_first_differences.2]
  rw [show π*(profileXi 1/27-27*profileXi 2/625) = (π*profileXi 1)/27-27*(π*profileXi 2)/625 by ring,
    show π*(27*profileXi 2/625-108*profileXi 3/2401) =
      27*(π*profileXi 2)/625-108*(π*profileXi 3)/2401 by ring]
  exact ⟨⟨by linarith only [h1.1,h2.2],by linarith only [h1.2,h2.1]⟩,
    ⟨by linarith only [h2.1,h3.2],by linarith only [h2.2,h3.1]⟩⟩

theorem profileXiTilde_four_sub_three_exact :
    profileXiTilde 4-profileXiTilde 3 = (79/81)*profileXi 4-(47/49)*profileXi 3 := by
  norm_num [profileXiTilde,profileFrequency]

theorem profileXiTilde_four_sub_three_of_enclosures
    (h3 : |π*profileXi 3-(-306/100)| ≤ 1/200)
    (h4 : |π*profileXi 4-(-292/100)| ≤ 1/200) :
    1/50 < profileXiTilde 4-profileXiTilde 3 := by
  rw [abs_le] at h3 h4
  have hπ : π < 315/100 := by
    have h := period_machin_enclosure
    dsimp only at h
    exact h.2.2.1.trans_lt h.2.2.2
  have he : π*(profileXiTilde 4-profileXiTilde 3) =
      (79/81)*(π*profileXi 4)-(47/49)*(π*profileXi 3) := by
    rw [profileXiTilde_four_sub_three_exact]
    ring
  apply (mul_lt_mul_iff_of_pos_left pi_pos).1
  rw [he]
  linarith only [h3.2,h4.1,hπ]

end

end PersymmetricExtremals.Chains.SineContinuum
