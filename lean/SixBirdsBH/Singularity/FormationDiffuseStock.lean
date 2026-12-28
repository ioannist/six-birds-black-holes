import SixBirdsBH.Singularity.FormationDiffuseCutoff

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
structure Profile where
  k : ℝ
  L : ℝ
  slow : k ∈ Ioo (0:ℝ) 1
  large : 16 ≤ L

namespace Profile
variable (s : Profile)

def α := (3+s.k)/2
def shape (x : ℝ) := (x^2 + θ x)^(-s.α)
def mass (r : ℝ) := ∫ x in (0:ℝ)..r, x^2*s.shape x
def loss (r : ℝ) := ∫ x in (0:ℝ)..r, x*s.shape x
def tailMass := (16 : ℝ)^(-s.k)/s.k
def tailLoss := (16 : ℝ)^(-s.k-1)/(s.k+1)
def amount := s.mass 16 + s.tailMass
def debit := s.loss 16 + s.tailLoss
def due (r : ℝ) := s.debit - s.loss r

theorem denom (x : ℝ) : 1 ≤ x^2 + θ x := by
  rcases le_total x 2 with h|h
  · rw [θ_early h]; nlinarith
  · nlinarith [(θ_bounds x).1]

theorem shape_cont : Continuous s.shape :=
  ((continuous_id'.pow 2).add θ_cont).rpow_const
    (fun x => Or.inl (zero_lt_one.trans_le (denom x)).ne')

theorem shape_bounds (x : ℝ) : s.shape x ∈ Ioc (0:ℝ) 1 := by
  refine ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le (denom x)) _,?_⟩
  have hn : -s.α ≤ 0 := by unfold α; linarith [s.slow.1]
  simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (denom x) hn

theorem diluted (x : ℝ) : x^2*s.shape x ≤ 1 := by
  have he : x^2 ≤ x^2+θ x := le_add_of_nonneg_right (θ_bounds x).1
  have hp := zero_lt_one.trans_le (denom x)
  have hn : -s.α ≤ -1 := by unfold α; linarith [s.slow.1]
  have hu := Real.rpow_le_rpow_of_exponent_le (denom x) hn
  rw [Real.rpow_neg_one] at hu
  exact (mul_le_mul he hu (s.shape_bounds x).1.le hp.le).trans (mul_inv_cancel₀ hp.ne').le

theorem dm (r : ℝ) : HasDerivAt s.mass (r^2*s.shape r) r :=
  primitive ((continuous_id'.pow 2).mul s.shape_cont) 0 r
theorem dl (r : ℝ) : HasDerivAt s.loss (r*s.shape r) r :=
  primitive (continuous_id'.mul s.shape_cont) 0 r
theorem mass_cont : Continuous s.mass :=
  continuous_iff_continuousAt.mpr fun x => (s.dm x).continuousAt
theorem loss_cont : Continuous s.loss :=
  continuous_iff_continuousAt.mpr fun x => (s.dl x).continuousAt

end Profile

end Source
end Plant

#print axioms Plant.Source.Profile.denom
#print axioms Plant.Source.Profile.shape_cont
#print axioms Plant.Source.Profile.shape_bounds
#print axioms Plant.Source.Profile.diluted
#print axioms Plant.Source.Profile.dm
#print axioms Plant.Source.Profile.dl
#print axioms Plant.Source.Profile.mass_cont
#print axioms Plant.Source.Profile.loss_cont
end SixBirdsBH.Singularity.Formation
