import SixBirdsBH.Closure.Smoothness.CompleteSuffix
import SixBirdsBH.Closure.Smoothness.CarrierEcho

/-! Allowed executed commands. Inputs are signed proper areas and the
two laboratory durations, never a proximity premise for a matrix. -/
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator Real Kronecker
namespace SixBirdsBH.Closure.Smoothness.CalibratedCommands
open SixBirdsQGGR ControlledWordBounds AcousticControls CalibratedPulses
  CoherentSelectorWord ReadoutReplacements
open SixBirdsBH.Evaporation (Qubit)
set_option synthInstance.maxSize 1600
set_option maxHeartbeats 1500000

structure Accuracy where
  b : ℝ
  pos : 0 < b
  cap : b ≤ 1

structure Lab where
  C : ℕ
  D : ℕ
  N : ℕ
  χ : ℝ
  L : ℝ
  strength : 0 < χ
  clock : 0 < L

variable (p : Accuracy) (l : Lab)
def selectTime := LaboratoryFrame.duration l.χ (periods p.b)
def selectWidth := (LaboratoryFrame.guard l.C l.D l.N l.strength p.pos p.cap l.clock).choose
def swapWidth := (LaboratoryExchange.exchange l.C l.strength p.pos p.cap l.clock).choose
theorem guards : 0 < selectWidth p l ∧ selectWidth p l < selectTime p l ∧
    l.L * selectWidth p l ≤ p.b ∧ 0 < swapWidth p l ∧
    swapWidth p l < LaboratoryExchange.length l.χ ∧ l.L * swapWidth p l ≤ p.b := by
  have h := (LaboratoryFrame.guard l.C l.D l.N l.strength p.pos p.cap l.clock).choose_spec
  have g := (LaboratoryExchange.exchange l.C l.strength p.pos p.cap l.clock).choose_spec
  exact ⟨h.1,h.2.1,h.2.2.1,g.1,g.2.1,g.2.2.1⟩

def selectors (t u : ℝ) :=
  Matrix.blockDiagonal fun n : Fin (l.N+1) => PeriodMatchedSelector.X *
    (LaboratoryFrame.lab l.C l.D n 1 l.χ u p.b * LaboratoryFrame.lab l.C l.D n 0 l.χ t p.b)
def idealSelectors := Matrix.blockDiagonal fun n : Fin (l.N+1) => flags n
def exchange (t : ℝ) := LaboratoryExchange.block l.C l.χ t

variable (v : Level → ℝ)
def count := (AcousticWord.finite v p.pos).choose
def axes : Fin (count p v) → Bool := (AcousticWord.finite v p.pos).choose_spec.choose
def angles : Fin (count p v) → ℝ := (AcousticWord.finite v p.pos).choose_spec.choose_spec.choose
def width := (AcousticWord.finite v p.pos).choose_spec.choose_spec.choose_spec.choose
theorem positive : 0 < width p v :=
  (AcousticWord.finite v p.pos).choose_spec.choose_spec.choose_spec.choose_spec.1

def includeVac (U : Bank) := Matrix.blockDiagonal (fun j : Option Level =>
  match j with | none => (1 : Spin) | some i => U i)

theorem acoustic {r : Fin (count p v) → ℝ} (h : ‖r - angles p v‖ < width p v) :
    Close (includeVac (AcousticWord.run (axes p v) r)) (includeVac (AcousticWord.aim v)) p.b := by
  apply parallel _ _ p.pos.le
  intro i
  cases i with
  | none => exact (ControlledWordBounds.exact (one_mem _)).weaken p.pos.le
  | some i =>
    exact (AcousticWord.finite v p.pos).choose_spec.choose_spec.choose_spec.choose_spec.2 r h i

variable {J : Type} [Fintype J] [DecidableEq J] (A : CMatrix J J) (ha : A.IsHermitian) (t : ℝ)
def radius := (PhysicalProcessor.isolated ha t p.pos p.cap).choose
theorem open_area : 0 < radius p A ha t := (PhysicalProcessor.isolated ha t p.pos p.cap).choose_spec.1

/-- Substitution in a controlled branch leaves every other branch
unchanged. This also covers the success exchange and the vacuum sector. -/
inductive Issued (p : Accuracy) : {I : Type} → [Fintype I] → [DecidableEq I] →
    CMatrix I I → CMatrix I I → Prop
  | spin {I : Type} [Fintype I] [DecidableEq I] (A : CMatrix I I)
      (ha : A.IsHermitian) (t u : ℝ) (hu : |u-t| ≤ radius p A ha t) :
      Issued p (SpectralContact.run A 0 u) (SpectralContact.run A 0 t)
  | choose (l : Lab) (t u : ℝ) (ht : |t-selectTime p l| ≤ selectWidth p l)
      (hu : |u-selectTime p l| ≤ selectWidth p l) :
      Issued p (selectors p l t u) (idealSelectors l)
  | receive (l : Lab) (t : ℝ) (ht : |t-LaboratoryExchange.length l.χ| ≤ swapWidth p l) :
      Issued p (exchange l t) (exchange l (LaboratoryExchange.length l.χ))
  | sound (v : Level → ℝ) (r : Fin (count p v) → ℝ) (hr : ‖r-angles p v‖ < width p v) :
      Issued p (includeVac (AcousticWord.run (axes p v) r)) (includeVac (AcousticWord.aim v))
  | control {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
      (s : Finset R) {U V : CMatrix I I} (h : Issued p U V) :
      Issued p (Matrix.blockDiagonal fun i => if i ∈ s then U else 1)
        (Matrix.blockDiagonal fun i => if i ∈ s then V else 1)

theorem bound {U V : CMatrix J J} (h : Issued p U V) : Close U V (6*p.b) := by
  induction h with
  | spin A ha t u hu =>
    exact ((PhysicalProcessor.isolated ha t p.pos p.cap).choose_spec.2 u hu).weaken
      (by linarith [p.pos])
  | choose l t u ht hu =>
    exact (LaboratoryFrame.guard l.C l.D l.N l.strength p.pos p.cap l.clock).choose_spec.2.2.2
      t u ht hu
  | receive l t ht =>
    exact ((LaboratoryExchange.exchange l.C l.strength p.pos p.cap l.clock).choose_spec.2.2.2
      t ht).weaken (by linarith [p.pos])
  | sound v r hr => exact (acoustic p v hr).weaken (by linarith [p.pos])
  | control s h ih =>
    apply parallel _ _ (by linarith [p.pos])
    intro i
    split
    · exact ih
    · exact (ControlledWordBounds.exact (one_mem _)).weaken (by linarith [p.pos])

#print axioms guards
#print axioms positive
#print axioms acoustic
#print axioms open_area
#print axioms bound
