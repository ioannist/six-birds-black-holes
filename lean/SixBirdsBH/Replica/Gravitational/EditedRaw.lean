import SixBirdsBH.Replica.Gravitational.EditedCut

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
open RecordKernel
variable {R : ℝ} {j : ℕ}


variable (s : Setup) (v : Side) (c : Mesh s.T)

variable (f : Payoffs)

def raw (d j : ℕ) :=
  ∫ w, readout s v (c.δ j) (rawTest s.T (c.δ j) (m:=c.N j) f) d w ∂μ s d

theorem marks_in {w : World} (hw : w.2 ∈ Icc 1 2)
    (u : BohrRadiation (level s v D w) m) :
    tapeIn (width s) (fun i => (u i).map Subtype.val) := by
  intro i ω he
  cases h : u i with
  | none => simp [h] at he
  | some a =>
    have hv := mem_emission_frequencies.mp a.2
    obtain ⟨j,k,hk⟩ := hv.2
    simp only [h,Option.map_some,Option.some.injEq] at he
    rw [← he,abs_of_pos hv.1,← hk]
    exact (sub_le_self _ (inside s v hw D k).1).trans (inside s v hw D j).2

theorem exact_at (j : ℕ) {e : ℝ} (he : e ∈ Icc 0 (width s))
    (z : Tape (c.N j)) (hz : tapeIn (width s) z) :
    s.full c (bookOf s f) j e z = rawTest s.T (c.δ j) f e z := by
  rw [Setup.full_eq]
  let k := events z
  have hc := decoded_at s c ((f k).comp (boundedView (width s) k)) j e z
  rw [if_pos rfl] at hc
  refine hc.trans ?_
  rw [ContinuousMap.comp_apply,rawTest]
  refine congrArg (⇑(f k)) (Prod.ext ?_ (funext fun i => ?_))
  · exact slot_eq (wide s) ((abs_of_nonneg he.1).trans_le he.2)
  exact reverse_raw (wide s) (c.pos j) (le_max_left _ _) i.rev.val z (c.time j).le hz

theorem raw_eq : entire s v c f = raw s v c f := by
  funext d j
  refine integral_congr_ae ?_
  filter_upwards [slope s d] with w hw
  change readout s v (c.δ j) (s.full c (bookOf s f) j) d w =
    readout s v (c.δ j) (rawTest s.T (c.δ j) (m:=c.N j) f) d w
  unfold readout jointBorn
  refine Finset.sum_congr rfl fun i _ => congrArg (fun y => prior s v d w i * y) ?_
  unfold bohrQuantumRecordExpectation
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [exact_at s c f j (inside s v hw d i) _ (marks_in s v hw u)]

theorem untouched : s.onSizes (entire s .base c f) =ᶠ[ordered] s.recorded c f := by
  rw [raw_eq]
  rw [Filter.EventuallyEq,ordered,eventually_curry_iff]
  filter_upwards [s.hn.eventually (eventually_ge_atTop 2)] with i hi
  exact Eventually.of_forall fun j => base s _ _ _ hi

#print axioms raw
#print axioms marks_in
#print axioms exact_at
#print axioms raw_eq
#print axioms untouched
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
