import SixBirdsBH.Closure.Smoothness.HeldCalibration

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.HeldDiary
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 750000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate

def input (b : Qubit) : Raw n × Charge := (enc b,none)
def output (b : Qubit) : Raw n × Charge := ((fun _ => 0),some b)

/-- PAP extension of the two active exchange blocks, on oscillator
labels and the genuinely vacant local cell. -/
def contact (n : ℕ) := generator (input (n:=n)) output

theorem live (b : Qubit) :
    fire (contact n) *ᵥ ket (enc b,none) = -Complex.I • ket (output b) := by
  apply active input output
  · intro i j h
    exact enc_injective (congrArg Prod.fst h)
  · intro i j h
    simpa [output] using h
  · intro i j
    simp [input,output]

theorem miss (a : Raw n) (ha : energy a ≠ 1) :
    fire (contact n) *ᵥ ket (a,none) = ket (a,none) := by
  apply outside
  · intro b h
    exact ha ((one_particle a).mpr ⟨b,congrArg Prod.fst h⟩)
  · intro b; simp [output]

/-- On success retain the fixed idle remainder. On a miss keep
the raw occupation, return the prepared fallback and mark failure. -/
def store (f r : Qubit) (x : Raw n × Charge) : Qubit × Debris n :=
  match x.2 with
  | none => (f,x.1,false,none)
  | some b => (b,enc r,true,none)

def localEntry (f r : Qubit) (a : Raw n) (b : Qubit) (s : Debris n) :=
  ∑ x, (fire (contact n) *ᵥ ket (a,none)) x *
    (if (b,s) = store f r x then (1:ℂ) else 0)

theorem localEntry_eq (f r : Qubit) (a : Raw n) (b : Qubit) (s : Debris n) :
    localEntry f r a b s =
      if b = flavor f a ∧ s = waste r a then price a else 0 := by
  unfold localEntry
  by_cases ha : energy a = 1
  · obtain ⟨l,rfl⟩ := (one_particle a).mp ha
    rw [live]
    rw [Finset.sum_eq_single (output (n:=n) l)]
    · simp [Pi.smul_apply,ket,output,store,waste,price,enc_energy,mul_ite]
    · intro x _ h
      simp [Pi.smul_apply,ket,h]
    · simp
  · rw [miss a ha,flavor_other _ _ ha]
    rw [Finset.sum_eq_single (a,none)]
    · simp [ket,store,waste,price,ha]
    · intro x _ h; simp [ket,h]
    · simp

/-- The extra constant phase in the previously checked two-pulse
dilation is common even on failed inputs. -/
theorem relabel (f r : Qubit) (a : Raw n) (b : Qubit) (s : Debris n) :
    slot f r a b s = localEntry f r a b s * -Complex.I := by
  rw [localEntry_eq,slot_value,ite_mul,zero_mul]

#print axioms live
#print axioms miss
#print axioms localEntry_eq
#print axioms relabel
end SixBirdsBH.Closure.Smoothness.HeldDiary
