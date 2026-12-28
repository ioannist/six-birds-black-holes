import SixBirdsBH.Replica.Gravitational.MarkedClock

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
open RecordKernel

/-- First take the physical tick to zero at a fixed size, then the
size through the specified subsequence. -/
def ordered : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

instance : NeBot ordered := by
  refine ⟨fun h => ?_⟩
  have he : ∀ᶠ _ in ordered, False := h.symm ▸ eventually_bot
  rw [ordered,eventually_curry_iff] at he
  exact he.exists.choose_spec.exists.choose_spec

theorem reach {u : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hi : ∀ᶠ i in atTop, Tendsto (u i) atTop (𝓝 (v i)))
    (ho : Tendsto v atTop (𝓝 L)) :
    Tendsto (fun p => u p.1 p.2) ordered (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [ordered,eventually_curry_iff]
  filter_upwards [hi,Metric.tendsto_nhds.mp ho _ (half_pos hε)] with i hi' he
  filter_upwards [Metric.tendsto_nhds.mp hi' _ (half_pos hε)] with j hj
  exact lt_of_le_of_lt (dist_triangle _ (v i) _)
    ((add_lt_add hj he).trans_eq (add_halves ε))

/-- Any counterexample to uniformity would select one bad schedule. -/
theorem schedules {u : ℕ → ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hu : ∀ b : ℕ → ℕ, Tendsto (fun d => u d (b d)) atTop (𝓝 L)) :
    Tendsto (fun p : ℕ × ℕ => u (n p.1) p.2) ordered (𝓝 L) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let P d j := dist (u d j) L < ε
  let b d := if h : ∃ j, ¬ P d j then h.choose else 0
  rw [ordered,eventually_curry_iff]
  filter_upwards [hn.eventually (Metric.tendsto_nhds.mp (hu b) _ hε)] with i hi
  refine Eventually.of_forall fun j => ?_
  by_contra hb
  have he : ∃ j, ¬ P (n i) j := ⟨j,hb⟩
  have ht : P (n i) (b (n i)) := hi
  rw [show b (n i) = he.choose from dif_pos he] at ht
  exact he.choose_spec ht

structure Mesh (T : ℝ) where
  N : ℕ → ℕ
  δ : ℕ → ℝ
  pos : ∀ j, 0 ≤ δ j
  time : ∀ j, N j * δ j = T
  tends : Tendsto δ atTop (𝓝 0)

/-- Source parameters and the prescribed prior. Mixed-word convergence
is a separate applicability question, never a field of this structure. -/
structure Setup where
  l : ℝ
  a : ℝ
  Φ : ℝ
  Ω : ℝ
  g : ℝ
  β : ℝ
  T : ℝ
  J : Band
  R : ∀ d, Reference d
  n : ℕ → ℕ
  h : 0 < l
  ha : 0 < a
  hΦ : 0 < Φ
  hΩ : 0 < Ω
  hβ : 0 ≤ β
  hT : 0 ≤ T
  hn : Tendsto n atTop atTop
  hm : Admitted h (SourceLimit.unitCost Φ l) J

namespace Setup
variable (s : Setup) (c : Mesh s.T)
abbrev C₀ := SourceLimit.unitCost s.Φ s.l
theorem pos : 0 < s.C₀ := by
  have := s.h
  have := s.hΦ
  unfold C₀ SourceLimit.unitCost
  positivity

abbrev μ (d : ℕ) := law s.h s.ha d
abbrev E (d : ℕ) (w : Sample) := X s.l s.a s.Φ d w
abbrev B (d : ℕ) := physical s.h s.ha (s.R d).r (s.R d).e (s.R d).W
abbrev π (d : ℕ) (w : Sample) := gibbs s.β (s.E d w) s.J

def Q (δ : ℝ) (f : ℝ → Tape m → ℝ) (d : ℕ) (w : Sample) :=
  jointBorn (s.E d w) (s.B d w) s.g s.Ω δ (s.π d w) f
def P (δ : ℝ) (f : ℝ → Tape m → ℝ) (d : ℕ) (w : Sample) :=
  jointPath (s.E d w) (s.B d w) s.g s.Ω δ (s.π d w) f

def onSizes (f : ℕ → ℕ → ℝ) (p : ℕ × ℕ) := f (s.n p.1) p.2

theorem clipping (bey : BeyTheorem24)
    (f : ∀ j, ℝ → Tape (c.N j) → ℝ) (hF : 0 ≤ F)
    (hf : ∀ j e r, |f j e r| ≤ F) (hb : ∀ j, JointBorel (f j)) :
    Tendsto (s.onSizes fun d j => ∫ w,
      |s.Q (c.δ j) (f j) d w - s.P (c.δ j) (f j) d w| ∂s.μ d)
      ordered (𝓝 0) := by
  refine schedules (u := fun d j => ∫ w,
    |s.Q (c.δ j) (f j) d w - s.P (c.δ j) (f j) d w| ∂s.μ d) s.hn (fun b => ?_)
  exact (hard_mean bey s.h s.ha s.pos s.g s.hΩ hF s.hβ s.hm s.R
    (fun d => c.N (b d)) (fun d => c.δ (b d)) (fun _ => c.pos _)
    (fun d => (c.time (b d)).le) (fun d => f (b d))
    (fun _ => hf _) (fun _ => hb _)).2

end Setup

#print axioms reach
#print axioms schedules
#print axioms Setup.pos
#print axioms Setup.clipping
end SixBirdsBH.Replica.Gravitational.MarkedLimit
