import SixBirdsBH.Replica.Gravitational.MarkedRecords
import SixBirdsBH.Replica.Gravitational.RecordKernelTrajectory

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
variable {R : ℝ} (hR : 0 ≤ R)

abbrev Slot (R : ℝ) := Icc (-R) R
abbrev Entry (R : ℝ) := Slot R × Slot R
abbrev Memory (R : ℝ) (k : ℕ) := Slot R × (Fin k → Entry R)

def slot := projIcc (-R) R (neg_le_self hR)

def blank (k : ℕ) : C(ℝ,Memory R k) :=
  ⟨fun e => (slot hR e,fun _ => (slot hR 0,slot hR 0)),
    continuous_projIcc.prodMk continuous_const⟩

/-- At the next emission n others will still be needed. It belongs at
position k-(n+1), in chronological order. -/
def put (k : ℕ) : Writer (Memory R k) := fun n =>
  ⟨fun p => (p.2.2.1,fun i => if i.val+n+1=k then (slot hR p.1,slot hR p.2.1) else p.2.2.2 i),
    (by
      refine Continuous.prodMk (by fun_prop) (continuous_pi fun i => ?_)
      by_cases he : i.val+n+1=k
      · simp only [if_pos he,slot]; fun_prop
      · simp only [if_neg he]; fun_prop)⟩

def book (f : C(Memory R k,ℝ)) : Meter (Memory R k) :=
  ⟨blank hR k,put hR k,f⟩

/-- The measured time/frequency pair for the j-th emission counted
from the end, with j=0 the last. The filler is never read for j below
the actual count. -/
def reverseSlot (T δ : ℝ) (j : ℕ) : {m : ℕ} → Tape m → Entry R
  | 0,_ => (slot hR 0,slot hR 0)
  | m+1,r =>
    match r 0 with
    | none => reverseSlot T δ j (Fin.tail r)
    | some ω => if events (Fin.tail r) = j then (slot hR (T-m*δ),slot hR ω)
                else reverseSlot T δ j (Fin.tail r)

def merge (T δ : ℝ) (z : Memory R k) (r : Tape m) : Memory R k :=
  (z.1,fun i => if i.val + events r < k then z.2 i else reverseSlot hR T δ i.rev.val r)

theorem none_slot (T δ : ℝ) (z : Memory R k) (r : Tape (m+1)) (h : r 0 = none) :
    merge hR T δ z r = merge hR T δ z (Fin.tail r) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [merge,events_cons r,h,ne_eq,not_true_eq_false,if_false,zero_add,reverseSlot]

theorem some_slot (T δ : ℝ) (z : Memory R k) (r : Tape (m+1))
    {ω : ℝ} (h : r 0 = some ω) :
    merge hR T δ z r =
      merge hR T δ (put hR k (events (Fin.tail r)) (T-m*δ,ω,z)) (Fin.tail r) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [merge,events_cons r,h,ne_eq,reduceCtorEq,not_false_eq_true,if_true,
    reverseSlot,put,ContinuousMap.coe_mk]
  have hi : i.rev.val = k-1-i.val := by simp [Fin.rev]; omega
  split_ifs <;> first | rfl | omega

theorem decoded (T δ : ℝ) (f : C(Memory R k,ℝ)) (z : Memory R k) (r : Tape m) :
    inspect T δ (put hR k) f m (events r) z r = f (merge hR T δ z r) := by
  induction m generalizing z with
  | zero =>
    have he : merge hR T δ z r = z := Prod.ext rfl
      (funext fun i => by simp [merge,events])
    rw [he,inspect,if_pos (by simp [events])]
  | succ m ih =>
    rw [inspect,events_cons]
    cases h : r 0 with
    | none =>
      rw [none_slot hR T δ z r h]
      simpa using ih z (Fin.tail r)
    | some ω =>
      rw [some_slot hR T δ z r h]
      simp only [ne_eq,reduceCtorEq,not_false_eq_true,if_true,add_comm 1]
      exact ih _ _

#print axioms none_slot
#print axioms some_slot
#print axioms decoded
end SixBirdsBH.Replica.Gravitational.MarkedLimit
