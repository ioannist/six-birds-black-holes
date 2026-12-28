import SixBirdsBH.Closure.Smoothness.NormalProgrammeLower

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalProgramme
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1520000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

namespace Console
open CompleteSuffix
variable {D : Type} [Fintype D] [Nonempty D]
variable {E : F → Type} [∀ j, Fintype (E j)] [∀ j, Nonempty (E j)]

/-- All unused sectors really occur. The controlled logical energies
are degenerate during the run, after diagonal preparation. -/
def blank (D : Type) [Fintype D] [Nonempty D] (p : Accuracy) : FiniteLaw (Option D) where
  mass x := x.elim (1-CalibratedPulses.flip p.b)
    (fun _ => CalibratedPulses.flip p.b / Fintype.card D)
  nonneg x := by
    obtain ⟨hl,hu,_⟩ := thermal p.pos p.cap
    cases x <;> simp only [Option.elim]
    · linarith
    · positivity
  total := by
    rw [Fintype.sum_option]
    simp only [Option.elim,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hc : (0:ℝ) < Fintype.card D := by positivity
    field_simp
    ring

theorem powered (p : Accuracy) (x : Option D) : 0 < (blank D p).mass x := by
  obtain ⟨hl,hu,_⟩ := thermal p.pos p.cap
  cases x <;> simp only [blank,Option.elim]
  · linarith
  · positivity

abbrev Cells (E : F → Type) := ∀ j, Option (E j)

def supply (E : F → Type) [∀ j, Fintype (E j)] [∀ j, Nonempty (E j)]
    (p : Accuracy) : FiniteLaw (Cells E) where
  mass x := ∏ j, (blank (E j) p).mass (x j)
  nonneg _ := Finset.prod_nonneg (fun _ _ => (powered _ _).le)
  total := by
    rw [← Fintype.prod_sum (fun j x => (blank (E j) p).mass x)]
    simp [FiniteLaw.total]

theorem all_sectors (p : Accuracy) (x : Cells E) : 0 < (supply E p).mass x :=
  Finset.prod_pos (fun _ _ => powered _ _)

/-- No independence of the settings or records is used within a run.
The devices are independent at preparation, before any coupling. -/
theorem defects (p : Accuracy) :
    1 - (supply E p).mass (fun _ => none) ≤ Fintype.card F * (6*p.b) := by
  have hh := (thermal p.pos p.cap).2.1
  have h := one_add_mul_le_pow (show -2 ≤ -CalibratedPulses.flip p.b by linarith)
    (Fintype.card F)
  simp only [supply,blank,Option.elim,Finset.prod_const, Finset.card_univ,sub_eq_add_neg]
  simp only [CalibratedPulses.flip] at *
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card F)) p.pos.le]

end Console

#print axioms Console.powered
#print axioms Console.all_sectors
#print axioms Console.defects
end SixBirdsBH.Closure.Smoothness.NormalProgramme
