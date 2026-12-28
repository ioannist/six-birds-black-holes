import SixBirdsBH.Closure.Smoothness.StoppedPackets

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.StoppedSource.Mail
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Closure.Approximate.ReceiverClock PhysicalRealizationGeometry
open CompletedFlaggedBell GroupedBellRecords ReadoutReplacements
open scoped Matrix
open Set
set_option maxHeartbeats 1300000
variable {M h w s t : ℝ}

/-- Parallel channels. Eleven places at B pay for six native
measurement bits, four local fine bits and the historical flag.
Use the same overprovision at A. -/
abbrev Tape := Fin 11 → Qubit
abbrev Pair := Qubit × Qubit

def pad (x : Pair) (f : Qubit) : Tape := fun i =>
  if i = 0 then x.1 else if i = 1 then x.2 else if i = 2 then f else 0

def sendA (c : Fine) := pad c.1.2 c.2.1
def sendB (c : Fine) := pad (c.1.1.swap + c.1.2) c.2.2

/-- At the station the message depends only on the two local
bank bits and the local flag. The supplied record index uses
the (X parity,Z parity) and (Z at A,X at A) chart. -/
def raw (x y : Pair) (f g : Qubit) : Fine := (((y-x).swap,x),(f,g))

theorem local_only (x y : Pair) (f g : Qubit) :
    sendA (raw x y f g) = pad x f ∧ sendB (raw x y f g) = pad y g := by
  simp [sendA,sendB,raw]

def restore (x y : Tape) := raw (x 0,x 1) (y 0,y 1) (x 2) (y 2)
def accept (x y : Tape) := decide (x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = 0 ∧ y 2 = 0)

theorem bits (c : Fine) :
    restore (sendA c) (sendB c) = c ∧
    accept (sendA c) (sendB c) = decide (c ∈ completedRecords) := by
  rcases c with ⟨⟨⟨a,b⟩,⟨x,y⟩⟩,f,g⟩
  norm_num [restore,raw,sendA,sendB,pad,accept,completedRecords,
    show (2:Fin 11) ≠ 0 by decide, show (2:Fin 11) ≠ 1 by decide,
    eq_comm (a:=x) (b:=b+x),eq_comm (a:=y) (b:=a+y),and_assoc] <;> ac_rfl

theorem erased (x y : Tape) :
    accept x (Function.update y 2 1) = false := by simp [accept]

def receive (x : Tape) (c w u y : ℝ) : Tape :=
  fun i => sample (line (x i) c w u y)

theorem delivered (hw : 0 < w) (x : Tape) (c u y : ℝ) (hu : |u-c| ≤ w/4) :
    receive x c w u y = x := by
  funext i
  simpa [receive] using band hw (x i) c u y 0 hu (by norm_num)

/-- A zero drift memory between the receipt and central processing. -/
def hold (x : Tape) (_t : ℝ) : Tape := x

theorem storage (x : Tape) (i : Fin 11) (t : ℝ) :
    HasDerivAt (fun u => sign (hold x u i)) 0 t ∧ hold x t = x :=
  ⟨hasDerivAt_const t (sign (x i)),rfl⟩

def spread (M : ℝ) := M/100000
def centreA (M : ℝ) := 1422*M/100000 + M/4000 + spread M
def centreB (M h : ℝ) := h+222*M/100000 + M/4000 + spread M

def savedA (M h a t : ℝ) (c : Fine) :=
  hold (receive (sendA c) (centreA M) (spread M)
    (efOutgoingNull M h a) (endV M h a)) (t-a)

def savedB (M h b t : ℝ) (c : Fine) :=
  hold (receive (sendB c) (centreB M h) (spread M)
    (geov M h b) (staticR M - geor M h b)) (t-b)

open AppendedHandler

def arrived {I : Type} (M h a b t : ℝ) (X : Fine → CMatrix I I)
    (p : Delivered) : CMatrix I I :=
  let x := savedA M h a t p.1
  let y := savedB M h b t p.1
  if p.2 = accept x y then X p.1 else 0

theorem blocks_return {I : Type} (hm : 0 < M) (a b t : ℝ)
    (ha : efOutgoingNull M h a = centreA M)
    (hb : geov M h b = centreB M h) (X : Fine → CMatrix I I) :
    (∀ c, restore (savedA M h a t c) (savedB M h b t c) = c) ∧
    arrived M h a b t X = appendIdeal X := by
  have hw : 0 < spread M := by unfold spread; positivity
  have d₁ (c : Fine) : savedA M h a t c = sendA c := by
    unfold savedA hold
    exact delivered hw _ _ _ _ (by rw [ha,sub_self,abs_zero]; positivity)
  have d₂ (c : Fine) : savedB M h b t c = sendB c := by
    unfold savedB hold
    exact delivered hw _ _ _ _ (by rw [hb,sub_self,abs_zero]; positivity)
  refine ⟨fun c => ?_,?_⟩
  · rw [d₁,d₂,(bits c).1]
  · funext p
    simp only [arrived,d₁,d₂,(bits _).2,appendIdeal]

#print axioms pad
#print axioms sendA
#print axioms sendB
#print axioms raw
#print axioms local_only
#print axioms restore
#print axioms accept
#print axioms bits
#print axioms erased
#print axioms receive
#print axioms delivered
#print axioms hold
#print axioms storage
#print axioms spread
#print axioms centreA
#print axioms centreB
#print axioms savedA
#print axioms savedB
#print axioms arrived
#print axioms blocks_return
end SixBirdsBH.Closure.Smoothness.StoppedSource.Mail
