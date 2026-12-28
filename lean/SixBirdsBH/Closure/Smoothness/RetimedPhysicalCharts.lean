import SixBirdsBH.Closure.Smoothness.RetimedIssuedMasterInput
import SixBirdsBH.Closure.Smoothness.RetimedSpacelike
import SixBirdsBH.Closure.Smoothness.RetimedBondi

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

variable {E H 𝒜 : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup H] [Module ℝ H] [Ring 𝒜] [Algebra ℂ 𝒜]

/-- The continuum half-order estimates on the actual stages. -/
structure Travel (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  lo : ℝ
  hi : ℝ
  positive : 0 < lo
  nonneg : 0 ≤ hi
  bound : ∀ u v : E, |B u v| ≤ hi * ‖u‖ * ‖v‖
  partner : ∀ v : E, ∃ u : E, ‖u‖ ≤ 1 ∧ lo * ‖v‖ ≤ |B u v|
  stages : List (SymplecticStage E B)

/-- A physical pulse and canonical field chart. The visit
time, normalized test amplitude and CCR phase are derived. -/
structure Visit (H 𝒜 : Type) [AddCommGroup H] [Module ℝ H] [Ring 𝒜] [Algebra ℂ 𝒜] where
  B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ
  skew : ∀ x y, B x y = -B y x
  X : H
  Y : H
  z : H
  y : H
  hm : B X Y = 1
  hy : B Y y = 0
  hx : B z X = 0
  hc : B z y ≠ 0
  χ : ℝ → ℝ
  t : ℝ
  ν : ℝ
  δ : ℝ
  motion : HasDerivAt χ ν t
  moves : ν ≠ 0
  window : 0 < δ
  W : H → 𝒜
  ccr : ∀ f g, W f * W g =
    Complex.exp (-Complex.I * ((B f g / 2 : ℝ) : ℂ)) • W (f + g)
  zero : W 0 = 1
  ω : 𝒜 →ₗ[ℂ] ℂ
  reg : ∀ v : H, Tendsto (fun u : ℝ => ω (W (u • v))) (𝓝[>] 0) (𝓝 (1:ℂ))

namespace Visit
variable (v : Visit H 𝒜)

def remote (s r : ℝ) := r • (v.y - ((v.χ v.t - v.χ s) * v.B v.z v.y) • v.X)
def portion (b : ℝ) := b • v.Y
def companion (s b : ℝ) := -(b*(v.χ v.t - v.χ s)) • v.z

def picked (s b r : ℝ) : Prop :=
  v.t-v.δ < s ∧ s < v.t ∧ v.χ v.t - v.χ s ≠ 0 ∧ b ≠ 0 ∧ 0 < r ∧
  v.B (v.portion b + v.companion s b) (v.remote s r) = 0 ∧
  v.ω (v.W (v.remote s r)) ≠ 0 ∧
  v.B (v.portion b) (v.remote s r) = Real.pi ∧
  (∀ k : ℤ, v.B (v.portion b) (v.remote s r) ≠ 2 * Real.pi * k)

theorem choose : ∃ s b r, v.picked s b r := by
  obtain ⟨s,hs,ht,ha⟩ := interval v.motion v.moves v.window
  obtain ⟨b,r,hb,hr,hf,hω,hπ,hk⟩ := probes v.B v.hy v.hx v.hc ha
    (by rw [v.skew v.Y v.X,v.hm]) (fun w => v.ω (v.W w)) v.reg
  exact ⟨s,b,r,hs,ht,ha,hb,hr,hf,hω,hπ,hk⟩

theorem cancels (x : H) : v.B x (-x) = 0 := by
  rw [map_neg]
  linarith [v.skew x x]

def reads (s b r : ℝ) : Prop :=
  let g := v.remote s r
  let f := v.portion b
  let a := f + v.companion s b
  v.ω (v.W a * v.W g * v.W (-a)) = v.ω (v.W g) ∧
  v.ω (v.W f * v.W g * v.W (-f)) ≠ v.ω (v.W g)
end Visit

#print axioms Travel
#print axioms Visit
#print axioms Visit.remote
#print axioms Visit.portion
#print axioms Visit.companion
#print axioms Visit.picked
#print axioms Visit.choose
#print axioms Visit.cancels
#print axioms Visit.reads
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
