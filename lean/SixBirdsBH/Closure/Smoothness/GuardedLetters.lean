import SixBirdsBH.Closure.Smoothness.GuardedMessage

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.ProtectedReader
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open Filter
open scoped Topology
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 1650000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {u d δ : ℝ}
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open NormalProgramme NormalProgramme.Console
open SixBirdsBH.Decoding PhysicalProcessor SpectralContact

namespace Mail

open SixBirdsBH.Closure TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
attribute [local instance] Classical.propDecidable
variable {f cap a : ℕ} {Z V W Y : Type}
attribute [local instance] readSet readEq spentSet spentEq
open Contexts

abbrev internal (f : ℕ) := Selected ({aPort f, aFlag f} : Finset (PortIndex f))

def innerOrder (f : ℕ) : internal f ≃ Fin 2 where
  toFun i := if i.val = aPort f then 0 else 1
  invFun i := if i = 0 then ⟨aPort f,by simp⟩ else ⟨aFlag f,by simp⟩
  left_inv i := by
    have h := i.property
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    apply Subtype.ext
    rcases h with h | h <;> simp [h,aPort,aFlag,Fin.ext_iff]
  right_inv i := by
    fin_cases i <;> simp [aPort,aFlag,Fin.ext_iff]

def outerOrder (t : Fin (f+5+1)) (a : ℕ) :
    (Radiation (schedule f) t.val ⊕ Fin a) ≃ Fin (t.val+a) :=
  (Equiv.sumCongr (radiationFinEquiv _ t.val (by omega)) (Equiv.refl _)).trans finSumFinEquiv

abbrev resident (f : ℕ) (_t : Fin (f+5+1)) := MultiInstruction (internal f)

def localOp (f : ℕ) (t : Fin (f+5+1)) (i : resident f t) : inside f :=
  ⟨⟨{aPort f,aFlag f},i.Outcome,Unit,inferInstance,inferInstance,
      inferInstance,inferInstance,i.instrument⟩, Finset.Subset.refl _⟩

abbrev Letter (f a : ℕ) := Action (schedule f) a (menu (resident f))

def Pointer : Letter f a → Type
  | .inl _ => Unit
  | .inr (.inl ⟨_,i⟩) => Device i.Outcome Unit
  | .inr (.inr ⟨_,.inl i⟩) => Device i.val.Outcome Unit
  | .inr (.inr ⟨_,.inr _⟩) => Four

instance pointerFinite (i : Letter f a) : Fintype (Pointer i) := by
  rcases i with t | (⟨t,i⟩ | ⟨t,i|i⟩) <;> simp only [Pointer] <;> infer_instance
instance pointerDec (i : Letter f a) : DecidableEq (Pointer i) := Classical.decEq _

def command : (i : Letter f a) → Message (Pointer i) (TemporalSource.Outcome (report (localOp f)) i)
  | .inl _ => quiet Unit PUnit PUnit.unit
  | .inr (.inl ⟨t,i⟩) => single false (outerOrder t a) i
  | .inr (.inr ⟨_,.inl i⟩) => single true (innerOrder f) i.val
  | .inr (.inr ⟨_,.inr _⟩) => bilateral

abbrev Tape (w : List (Letter f a)) := ProgramHistory Pointer w

def assemble : (w : List (Letter f a)) →
    Message (Tape w) (VisibleHistory (report (localOp f)) w)
  | [] => quiet PUnit PUnit PUnit.unit
  | i::w => (command i).join (assemble w)

def capWord {lim : Limits} (c : Context (schedule f) cap (menu (resident f)) lim) :
    Message (Tape c.2.val) (Records (localOp f) c) where
  p := (assemble c.2.val).p
  q := (assemble c.2.val).q
  left := (assemble c.2.val).left
  right := (assemble c.2.val).right
  label z := (((),(assemble c.2.val).label z),())
  collect l r := (((),(assemble c.2.val).collect l r),())
  inverse z := by rw [Message.inverse]

theorem collected {lim : Limits} (c : Context (schedule f) cap (menu (resident f)) lim)
    (z : Tape c.2.val) :
    (capWord c).collect ((capWord c).left z) ((capWord c).right z) =
      (((),(assemble c.2.val).label z),()) :=
  (capWord c).inverse z

end Mail

#print axioms Mail.innerOrder
#print axioms Mail.outerOrder
#print axioms Mail.command
#print axioms Mail.assemble
#print axioms Mail.collected
end SixBirdsBH.Closure.Smoothness.ProtectedReader
