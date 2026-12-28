import SixBirdsBH.Replica.Gravitational.EditedRetention
import SixBirdsBH.Replica.Gravitational.EditedObserve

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

variable (b : ℕ → ℕ)

def score (f : ScoreAt s k) (p : ℕ × World) :=
  readout s v (c.δ (b p.1)) (observe s c f (b p.1)) p.1 p.2

def diff (f : ScoreAt s k) (p : ℕ × World) :=
  score s v c b f p - score s .base c b f p

theorem atom_zero (bey : BeyTheorem24) {u : ℝ} (hu : 0 ≤ u)
    {A : ℝ≥0} {f : C(History (width s) k,ℝ)} (hf : LipschitzWith A f) :
    Tendsto (diff s v c b (probe u f)) (lawAt s) (𝓝 0) := by
  obtain ⟨U,hU,h⟩ := tick_bound s c
  let t : Tests := {
    N := fun d => c.N (b d)
    δ := fun d => c.δ (b d)
    ceiling := U
    T := s.T
    F := ‖f‖
    L := A
    f := fun d => fixedCount (wide s) s.T (c.δ (b d)) f
    positive := ⟨hU,s.hT,norm_nonneg _,A.coe_nonneg⟩
    clock := fun d => ⟨c.pos _, h _⟩
    horizon := fun d => (c.time (b d)).le
    bound := fun _ => fixed_bound _ _ _ _
    lip := fun _ => fixed_lip _ _ _ hf _ }
  refine (retained s v bey t hu).congr' ?_
  filter_upwards [typical s] with p hp
  unfold diff score
  rw [read_probe s v c _ _ _ _ hp,read_probe s .base c _ _ _ _ hp]
  rfl

theorem score_bound (f : ScoreAt s k) (p : ℕ × World) :
    |score s v c b f p| ≤ ‖f‖ :=
  bound s v (norm_nonneg f) (s.one_bound c (book (wide s) f) k _) (c.pos _) _ _

theorem score_add (f g : ScoreAt s k) (p : ℕ × World) :
    score s v c b (f+g) p = score s v c b f p + score s v c b g p := by
  have he (j e) (z : Tape (c.N j)) : observe s c (f+g) j e z =
      observe s c f j e z + observe s c g j e z := by
    rw [decoded_at,decoded_at,decoded_at];split <;> simp
  unfold score readout jointBorn bohrQuantumRecordExpectation
  simp only [he,mul_add,Finset.sum_add_distrib]

theorem diff_add (f g : ScoreAt s k) (p : ℕ × World) :
    diff s v c b (f+g) p = diff s v c b f p + diff s v c b g p := by
  unfold diff
  rw [score_add,score_add]
  ring

theorem diff_bound (f : ScoreAt s k) (p : ℕ × World) :
    |diff s v c b f p| ≤ ‖f‖ + ‖f‖ :=
  (abs_sub _ _).trans (add_le_add (score_bound _ _ _ _ _ _) (score_bound _ _ _ _ _ _))

#print axioms score
#print axioms diff
#print axioms atom_zero
#print axioms score_bound
#print axioms score_add
#print axioms diff_add
#print axioms diff_bound
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
