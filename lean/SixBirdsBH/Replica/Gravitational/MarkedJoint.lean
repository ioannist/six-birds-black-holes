import SixBirdsBH.Replica.Gravitational.MarkedRange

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
abbrev Readings (k : ℕ) := ℝ × (Fin k → ℝ × ℝ)
abbrev Payoffs := ∀ k, C(Readings k, ℝ)

def boundedView (R : ℝ) (k : ℕ) : C(Memory R k,Readings k) :=
  ⟨fun z => (z.1.val,fun i => ((z.2 i).1.val,(z.2 i).2.val)),by fun_prop⟩

def rawTest (T δ : ℝ) (f : Payoffs) (e : ℝ) (r : Tape m) :=
  f (events r) (e,fun i => rawSlot T δ i.rev.val r)

open RecordKernel
namespace Setup
variable (s : Setup) (c : Mesh s.T)

variable (f : Payoffs)

def books (k : ℕ) := book s.radius_pos ((f k).comp (boundedView s.radius k))

theorem book_bound (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) (k : ℕ) :
    ‖(s.books f k).score‖ ≤ F :=
  (ContinuousMap.norm_le _ hF).mpr fun _ => hf _ _

theorem measure_slots (j : ℕ) {e : ℝ} (he : e ∈ Icc 0 s.radius)
    (r : Tape (c.N j)) (hr : tapeIn s.radius r) :
    s.full c (s.books f) j e r = rawTest s.T (c.δ j) f e r := by
  rw [full_eq]
  let k := events r
  let z := blank s.radius_pos k e
  change inspect s.T (c.δ j) (put s.radius_pos k) ((f k).comp (boundedView s.radius k))
    (c.N j) (events r) z r = _
  rw [decoded,ContinuousMap.comp_apply,rawTest]
  refine congrArg (⇑(f k)) (Prod.ext ?_ (funext fun i => ?_))
  · exact slot_eq s.radius_pos ((abs_of_nonneg he.1).trans_le he.2)
  · change (((merge s.radius_pos s.T (c.δ j) z r).2 i).1.val,
      ((merge s.radius_pos s.T (c.δ j) z r).2 i).2.val) = _
    have ht : ¬ i.val + events r < k := by unfold k; omega
    simp only [merge,if_neg ht]
    exact reverse_raw s.radius_pos (c.pos j) (le_max_left _ _) i.rev.val r (c.time j).le hr

def recorded := s.onSizes fun d j => ∫ w,
  s.Q (c.δ j) (rawTest s.T (c.δ j) (m := c.N j) f) d w ∂s.μ d

theorem honest : s.quantumLaw c (s.books f) = s.recorded c f := by
  funext p
  let d := s.n p.1
  let j := p.2
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  unfold Q jointBorn
  refine Finset.sum_congr rfl fun i _ => congrArg (fun y => s.π d w i * y) ?_
  unfold bohrQuantumRecordExpectation
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
  rw [s.measure_slots c f j (s.energy_range w i) _ (s.frequency_range w u)]

/-- Joint finite-horizon law including the initial energy, the count
and the entire ordered list of pairs. Arbitrary bounded continuous
tests on each count stratum, no regularity across different counts. -/
theorem recorded_limit (bey : BeyTheorem24)
    (hr : DeterministicRows s.h s.R s.n) (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) :
    ∃ B, Tendsto (s.prediction (s.books f)) atTop (𝓝 B) ∧
      Tendsto (s.recorded c f) ordered (𝓝 B) := by
  obtain ⟨B,hB,_,hu⟩ := s.all_laws c (s.books f) bey hr hF (s.book_bound f hF hf)
  rw [s.honest c f] at hu
  exact ⟨B,hB,hu⟩

end Setup

#print axioms Setup.book_bound
#print axioms Setup.measure_slots
#print axioms Setup.honest
#print axioms Setup.recorded_limit
end SixBirdsBH.Replica.Gravitational.MarkedLimit
