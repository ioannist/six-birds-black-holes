import SixBirdsBH.Singularity.FormationLiteralPulse
import SixBirdsBH.Singularity.FormationDiffuseTail
import SixBirdsBH.Singularity.FormationDiffuseAxis
import SixBirdsBH.Singularity.FormationMember

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
def low : ℝ := 999/1000
theorem low_pos : 0 < low := by norm_num [low]
theorem low_le : low ≤ 1 := by norm_num [low]

structure FrontData where
  s : Profile
  S : ℝ
  H : Pulse S (S+8)

namespace FrontData
variable (f : FrontData)
def width (w : ℝ) :=
  0 < w ∧ w ≤ 8 ∧ low*w/8 ≤ 1 ∧ ∀ t ∈ Icc f.S (f.S+w), f.H.value t ≤ 1/2
def D := max 1 (1/f.s.amount)
def reserve := f.s.debit + f.s.tailLoss/2
def margin (w : ℝ) := min (1/1000) ((low*w/8)/8)

theorem width_ok : ∃ w, f.width w :=
  onset low_le f.H.cont.continuousAt (f.H.early le_rfl)

theorem wide : 1 ≤ f.D := le_max_left _ _
theorem reserve_pos : 0 < f.reserve := by
  have hh := (f.s.charge (x:=0) (by norm_num)).1
  unfold Profile.due at hh
  rw [f.s.loss_zero] at hh
  unfold reserve
  linarith [f.s.beyond]

def legal (w μ : ℝ) :=
  0 < μ ∧ μ ≤ 1/1000 ∧ μ*f.s.amount ≤ allowance low w f.D ∧ μ*f.reserve ≤ margin w

theorem weak {w : ℝ} (h : f.width w) : ∀ᶠ μ in 𝓝[>] (0:ℝ), f.legal w μ := by
  have ho := f.s.stock_pos
  have hp := f.reserve_pos
  have he := allowance_pos low_pos h.1 f.wide
  have hh : 0 < margin w := by
    have := low_pos
    have := h.1
    unfold margin
    positivity
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/1000 by norm_num)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos he ho)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hh hp))] with μ hu h₀ h₁ h₂
  exact ⟨hu,le_of_lt h₀,((lt_div_iff₀ ho).mp h₁).le,((lt_div_iff₀ hp).mp h₂).le⟩

end FrontData

/-- ζ and the held concentrated pulse may still vary across
these installations. y is the logarithm of the time-only lapse
normalization from the distant splice. -/
structure Held (f : FrontData) (μ : ℝ) where
  ζ : ℝ
  U : ℝ
  small : ζ ∈ Ioc (0:ℝ) 1
  part : U ∈ Icc (0:ℝ) (1/8)
  h : Pulse f.S (f.S+9)
  y : ℝ → ℝ
  cont : Continuous y
  distant : ∀ t ∈ Icc (f.S-4) (f.S+9), |y t| ≤ ζ*μ*f.s.tailLoss/2

namespace Held
variable {f : FrontData} {μ : ℝ} (e : Held f μ)

def B (q : ℝ × ℝ) := Real.exp (e.y q.1 - e.ζ*μ*f.s.due q.2)
def remain (t : ℝ) := 1-(e.U*f.H.value t + e.h.value t/16)
def plant (a : ℝ) : Plant where
  S := f.S
  B := e.B
  a := a
  L := 3*f.s.L
  P := shoulder f.s.L f.s.large
  total := (average f.s.L f.s.large).total
  Q := two
  cut := cut
  stock := μ*f.s.amount
  diffuse := fun r => μ*f.s.mass r
  retained := e.remain
  incoming := f.H.value
  b := 1
  l := low

end Held

end Source
end Plant

#print axioms Plant.Source.low_pos
#print axioms Plant.Source.low_le
#print axioms Plant.Source.FrontData.width_ok
#print axioms Plant.Source.FrontData.wide
#print axioms Plant.Source.FrontData.reserve_pos
#print axioms Plant.Source.FrontData.weak
#print axioms Plant.Source.Held.plant
end SixBirdsBH.Singularity.Formation
