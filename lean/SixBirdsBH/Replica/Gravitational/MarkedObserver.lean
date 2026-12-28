import SixBirdsBH.Replica.Gravitational.MarkedOrder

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
/-- A continuous observation of exactly k marks. For example take a compact
tuple of slots with one initial-energy slot and k time/frequency slots. -/
structure Meter (H : Type*) [MetricSpace H] where
  init : C(ℝ,H)
  write : Writer H
  score : C(H,ℝ)

open RecordKernel
namespace Setup
variable (s : Setup) (c : Mesh s.T)

local instance markedMeasurable : MeasurableSpace (Coupling D) := borel _
local instance markedBorel : BorelSpace (Coupling D) := ⟨rfl⟩

theorem data {f : ℝ → Tape m → ℝ} (hb : JointBorel f) (δ : ℝ) (d : ℕ) :
    Measurable (s.Q δ f d) ∧ Measurable (s.P δ f d) :=
  measured (hard_meas s.h s.a s.C₀ d) (matrix_meas s.h s.ha (s.R d)) s.g δ s.hΩ
    (gibbs_meas (hard_meas s.h s.a s.C₀ d) s.β s.J) hb

theorem bounded {f : ℝ → Tape m → ℝ} (hF : 0 ≤ F) (hf : ∀ e r, |f e r| ≤ F)
    (hδ : 0 ≤ δ) (d : ℕ) (w : Sample) :
    |s.Q δ f d w| ≤ F ∧ |s.P δ f d w| ≤ 3*F := by
  rcases d.eq_zero_or_pos with hd | hd
  · subst d
    simp [Q,P,jointBorn,jointPath,hF]
  have hp := normalized s.β (s.E d w) s.J
  have he := joint_bounds (s.E d w) (s.B d w) (g := s.g) s.hΩ hδ hF _ hp.1 (hp.2 hd) hf
  have hu := abs_sub (s.Q δ f d w) (s.Q δ f d w - s.P δ f d w)
  rw [sub_sub_cancel] at hu
  exact ⟨he.1,hu.trans ((add_le_add he.1 he.2).trans_eq (by ring))⟩

variable (b : Meter H)

def one (k j : ℕ) (e : ℝ) : Tape (c.N j) → ℝ :=
  inspect s.T (c.δ j) b.write b.score (c.N j) k (b.init e)

def finiteValue (k d : ℕ) (w : Sample) :=
  observe (s.E d w) s.β s.J s.T b.init
    ((chain (s.E d w) (s.B d w) s.g s.hΩ).head s.T b.write b.score k)

def nativeValue (k : ℕ) :=
  prior s.l s.Φ s.β s.J (first s.l s.Φ s.T b.init
    ((native s.h s.g s.Φ s.hΩ).head s.T b.write b.score k))

omit [CompactSpace H] in
theorem one_borel (k j : ℕ) : JointBorel (s.one c b k j) :=
  inspect_borel _ _ _ _ _ _ _

theorem one_bound (k j : ℕ) (e : ℝ) (r : Tape (c.N j)) :
    |s.one c b k j e r| ≤ ‖b.score‖ := inspect_le _ _ _ _ _ _ _

theorem one_clock (k d : ℕ) (w : Sample) :
    Tendsto (fun j => s.P (c.δ j) (s.one c b k j) d w)
      atTop (𝓝 (s.finiteValue b k d w)) :=
  clock_limit _ _ _ _ _ _ _ c.pos c.time c.tends _ _ _ _

include c in
theorem finite_data (k d : ℕ) :
    Measurable (s.finiteValue b k d) ∧ ∀ w, |s.finiteValue b k d w| ≤ 3 * ‖b.score‖ := by
  have hu (j : ℕ) := (s.data (s.one_borel c b k j) (c.δ j) d).2
  exact ⟨measurable_of_tendsto_metrizable hu (tendsto_pi_nhds.mpr (s.one_clock c b k d)),
    fun w => le_of_tendsto ((s.one_clock c b k d w).abs)
      (.of_forall fun j => (s.bounded (norm_nonneg _) (s.one_bound c b k j) (c.pos j) d w).2)⟩

end Setup

#print axioms Setup.data
#print axioms Setup.bounded
#print axioms Setup.one_borel
#print axioms Setup.one_bound
#print axioms Setup.one_clock
#print axioms Setup.finite_data
end SixBirdsBH.Replica.Gravitational.MarkedLimit
