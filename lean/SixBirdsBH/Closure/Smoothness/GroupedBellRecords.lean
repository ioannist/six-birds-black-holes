import SixBirdsBH.Closure.Smoothness.CompletedFlaggedBell
import SixBirdsBH.Instruments.Composition

/-! Complete histories. The declared flags and parity reports are visible,
the second Kraus index is not. All trace distances below are taken AFTER
summing that hidden index separately inside each record. -/
noncomputable section
open scoped Matrix Kronecker ComplexOrder MatrixOrder
namespace SixBirdsBH.Closure.Smoothness.GroupedBellRecords
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open SixBirdsBH.Access.TerminalField FilteredPortSource CompletedFlaggedBell

variable {I O C K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype C] [DecidableEq C] [Fintype K]

def blocks (M : Instrument I O C K) (ρ : Density I) (c : C) :=
  M.branch c ρ.matrix

theorem normalized (M : Instrument I O C K) (ρ : Density I) :
    ∑ c, ((blocks M ρ c).trace).re = 1 := M.probability_sum ρ

def selected (M : Instrument I O C K) (Y : Finset C) : CMatrix I I :=
  ∑ c ∈ Y, ∑ k, (M.op c k)ᴴ * M.op c k

theorem selected_effect (M : Instrument I O C K) (Y : Finset C) :
    (selected M Y).PosSemidef ∧ (1 - selected M Y).PosSemidef := by
  have hp (A : Finset C) : (selected M A).PosSemidef :=
    Matrix.posSemidef_sum A (fun c _ => Matrix.posSemidef_sum _
      fun k _ => Matrix.posSemidef_conjTranspose_mul_self _)
  have he := Finset.sum_add_sum_compl Y (fun c => ∑ k, (M.op c k)ᴴ * M.op c k)
  rw [M.complete] at he
  change selected M Y + selected M Yᶜ = 1 at he
  exact ⟨hp Y, by rw [← he, add_sub_cancel_left]; exact hp _⟩

/-- A subnormalized branch is sufficient. -/
theorem event_mass (M : Instrument I O C K) (Y : Finset C) (X : CMatrix I I) :
    mass Y (fun c => M.branch c X) = (selected M Y * X).trace.re := by
  simp only [mass, Instrument.branch, krausMap, selected,
    Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]

theorem visible_loss (M : Instrument I O C K) (ρ : Density I)
    (Y : Finset C) (cap : C → CMatrix O O) (hc : ∑ c, (cap c).trace.re = 1) :
    |mass Y cap - (selected M Y * ρ.matrix).trace.re| ≤ halfDistance cap (blocks M ρ) := by
  rw [← event_mass]
  exact mass_stability Y cap _ (hc.trans (normalized M ρ).symm)

def simple (M : KrausFamily I O C) : Instrument I O C Unit where
  op c _ := M.op c
  complete := by simpa using M.complete

variable {R : Type} [Fintype R] [DecidableEq R]
abbrev Port (R : Type) := R × Ports

def test (R : Type) [Fintype R] [DecidableEq R] :=
  (simple fineInstrument).withReference R

theorem test_effect : selected (test R) completedRecords =
    (1 : CMatrix R R) ⊗ₖ nominalEffect := by
  rw [← fine_nominal_effect]
  simp only [selected, test, Instrument.withReference, simple, Fintype.sum_unique, yesEffect,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  ext i j
  simp [Matrix.kronecker_apply, Matrix.sum_apply, Finset.mul_sum]

/-- Every realization, with its own hidden Kraus labels. The field
comparison is made on the full visible output for that realization.
The first two losses need only hold on the tested event. -/
theorem completed (actual : Instrument I O Fine K) (ρ : Density I)
    (src cap : Fine → CMatrix O O) (hc : ∑ c, (cap c).trace.re = 1)
    (hsrc : mass completedRecords (history fineInstrument source) -
      mass completedRecords src < 1/20)
    (hcap : mass completedRecords src - mass completedRecords cap ≤ 7/250)
    (himpl : halfDistance cap (blocks actual ρ) ≤ 33/64000) :
    let E := selected actual completedRecords
    E.PosSemidef ∧ (1-E).PosSemidef ∧
    mass completedRecords (blocks actual ρ) = (E * ρ.matrix).trace.re ∧
    147559/207360 < (E * ρ.matrix).trace.re := by
  have hd := (abs_le.mp (visible_loss actual ρ completedRecords cap hc)).2
  rw [history_mass, fine_nominal_effect, nominal_yes] at hsrc
  exact ⟨(selected_effect _ _).1,(selected_effect _ _).2,event_mass _ _ _,by linarith⟩

#print axioms normalized
#print axioms selected_effect
#print axioms event_mass
#print axioms visible_loss
#print axioms test_effect
#print axioms completed
end SixBirdsBH.Closure.Smoothness.GroupedBellRecords
