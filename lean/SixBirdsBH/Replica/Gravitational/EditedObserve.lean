import SixBirdsBH.Replica.Gravitational.EditedDistance
import SixBirdsBH.Replica.Gravitational.EditedMeasured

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

def width := max s.T (cap s.C₀ s.Φ)
theorem wide : 0 ≤ width s := s.hT.trans (le_max_left _ _)
theorem inside {w : World} (hw : w.2 ∈ Icc 1 2) (d : ℕ) (i : Fin d) :
    level s v d w i ∈ Icc 0 (width s) :=
  ⟨(in_range s v hw d i).1,(in_range s v hw d i).2.trans (le_max_right _ _)⟩

abbrev ScoreAt (k : ℕ) := C(Memory (width s) k,ℝ)
def probe (u : ℝ) (f : C(History R k,ℝ)) : C(Memory R k,ℝ) :=
  ⟨fun z => Real.exp (-(u*z.1.val))*f z.2, by fun_prop⟩

def observe (f : ScoreAt s k) (j : ℕ) :=
  s.one c (book (wide s) f) k j

theorem decoded_at (f : ScoreAt s k) (j : ℕ) (e : ℝ) (z : Tape (c.N j)) :
    observe s c f j e z = if k = events z then
      f (slot (wide s) e,history (wide s) k s.T (c.δ j) z) else 0 := by
  change inspect s.T (c.δ j) (put (wide s) k) f (c.N j) k (blank (wide s) k e) z = _
  split
  next h =>
    have he := decoded (wide s) s.T (c.δ j) f (blank (wide s) k e) z
    rw [← h] at he
    rw [he]
    refine congrArg f (Prod.ext rfl (funext fun i => ?_))
    change (if i.val + events z < k then _ else _) = _
    rw [if_neg (by omega)]
    rfl
  next h => exact supported_count _ _ _ _ _ _ _ h

theorem read_probe (u : ℝ) (f : C(History (width s) k,ℝ)) (j : ℕ)
    (d : ℕ) {w : World} (hw : w.2 ∈ Icc 1 2) :
    readout s v (c.δ j) (observe s c (probe u f) j) d w =
      readout (m:=c.N j) s v (c.δ j) (fun e z => Real.exp (-(u*e)) *
        fixedCount (wide s) s.T (c.δ j) f z) d w := by
  unfold readout jointBorn
  refine Finset.sum_congr rfl fun i _ => congrArg (fun x => prior s v d w i * x) ?_
  have hi := inside s v hw d i
  have he := slot_eq (wide s) ((abs_of_nonneg hi.1).trans_le hi.2)
  have hc : observe s c (probe u f) j (level s v d w i) =
      fun z => Real.exp (-(u*level s v d w i))*fixedCount (wide s) s.T (c.δ j) f z := by
    funext z
    rw [decoded_at]
    simp only [probe,ContinuousMap.coe_mk,he,fixedCount,mul_ite,mul_zero]
  rw [hc]

theorem tick_bound : ∃ U : ℝ, 0 ≤ U ∧ ∀ j, c.δ j ≤ U := by
  obtain ⟨U,hU⟩ := c.tends.bddAbove_range
  exact ⟨U,(c.pos 0).trans (hU ⟨_,rfl⟩),fun j => hU ⟨j,rfl⟩⟩

#print axioms width
#print axioms wide
#print axioms inside
#print axioms probe
#print axioms observe
#print axioms decoded_at
#print axioms read_probe
#print axioms tick_bound
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
