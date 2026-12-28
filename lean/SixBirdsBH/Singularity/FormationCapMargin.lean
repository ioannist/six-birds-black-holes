import SixBirdsBH.Singularity.FormationTransient

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Profile
variable (s : Profile)

theorem power_mass : s.amount = s.mass 4 + (4:ℝ)^(-s.k)/s.k := by
  let G := fun z : ℝ => s.mass z + z^(-s.k)/s.k
  have hd (x : ℝ) (hx : 4 ≤ x) : HasDerivAt G 0 x := by
    have hp : 0 < x := by linarith
    have hk := s.slow.1
    refine ((s.dm x).add
      ((Real.hasDerivAt_rpow_const (p:=-s.k) (Or.inl hp.ne')).div_const s.k)).congr_deriv ?_
    rw [(s.powers hx).1]
    field_simp
    <;> ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=4) (b:=16) (f:=G) (f':=fun _ => 0) (by
      rw [uIcc_of_le (by norm_num : (4:ℝ) ≤ 16)]
      exact fun _ hx => hd _ hx.1) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at he
  exact sub_eq_zero.mp he.symm

theorem half {α : ℝ} (ha : 0 ≤ α) (hk : s.k = (1-α)/2) : s.k ≤ 1/2 := by linarith

theorem margin (hk : s.k ≤ 1/2) {r : ℝ} (hr : r ∈ window) :
    s.mass r + 1 ≤ s.amount ∧ s.mass r ≤ 101/50 := by
  have ht := s.slow.1
  have hg : (1:ℝ)/2 ≤ (4:ℝ)^(-s.k) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (show -(1/2:ℝ) ≤ -s.k by linarith)
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),← Real.sqrt_eq_rpow,
      show Real.sqrt 4 = 2 by norm_num] at hh
    simpa [one_div] using hh
  have h₀ : 0 ≤ r := by linarith [hr.1]
  have hu := intervalIntegral.integral_mono_on (μ:=volume) h₀
    (((continuous_id'.pow 2).mul s.shape_cont).intervalIntegrable 0 r)
    (intervalIntegrable_const (c:=(1:ℝ))) (fun x _ => s.diluted x)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at hu
  rw [s.power_mass]
  exact ⟨add_le_add (s.mass_mono (by linarith [hr.2])) ((le_div_iff₀ ht).mpr (by linarith)),
    hu.trans hr.2⟩
end Profile

end Source
end Plant

#print axioms Plant.Source.Profile.power_mass
#print axioms Plant.Source.Profile.half
#print axioms Plant.Source.Profile.margin
end SixBirdsBH.Singularity.Formation
