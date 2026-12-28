import SixBirdsBH.Examples.BudgetControls
import SixBirdsBH.Recovery.InputKernel.Decision
import SixBirdsBH.Decoding.Status.SourceWord
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Baseline cut rank alone does not determine original recovery budgets.
Both literal legal schedules fix the original all-zero physical source at
every clock. Matrix.rank below is the reduced density operator's complex
matrix rank, not the stabilizer support dimension r_A. The latter is related
to cut entropy by the existing stabilizerRadiation_entropy_rank theorem;
equality of the actual reduced density and entropy retains that distinction.
Their actual diary/Ref locations, and hence their clock-one
classical and coherent budgets, differ. This does not refute a joint law that
retains the diary/common-blank-coset orientation. Source author self-review
only; Root owns compilation and independent review. -/
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery.RankCountercontrol
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Decoding SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Recovery.InputKernel.Decision

abbrev Physical := ClassicalWires (Fin 1) (Fin 0) (Fin 1)
def diary : Physical := .inl 0
def blank : Physical := .inr (.inr 0)

def wireChart : Physical ≃ Bool where
  toFun
    | .inl _ => false
    | .inr (.inl f) => Fin.elim0 f
    | .inr (.inr _) => true
  invFun b := if b then blank else diary
  left_inv p := by
    rcases p with d | f | z
    · fin_cases d; rfl
    · exact Fin.elim0 f
    · fin_cases z; rfl
  right_inv b := by cases b <;> rfl

def order : Physical ≃ Fin 2 := wireChart.trans finTwoEquiv.symm

/-- Literal chronological CX_DZ; CX_ZD; CX_DZ, before first emission. -/
def swapWord : List (CliffordGate Physical) :=
  [.cx diary blank (by decide),.cx blank diary (by decide),.cx diary blank (by decide)]

private def initialEmbedding (t : Fin 2) (ht : t.val=0) : Physical ↪ Hole order t.val where
  toFun p := ⟨p,by simpa only [ht] using Nat.zero_le (order p).val⟩
  inj' a b h := congrArg Subtype.val h

def idle : LegalSchedule order := SixBirdsBH.Examples.idleSchedule order

def swapped : LegalSchedule order where
  word t := if ht : t.val=0 then
    swapWord.map (CliffordGate.map (initialEmbedding t ht)) else []

private theorem swapped_compiled_one : swapped.compiled 1 = swapWord := by rfl
private theorem swapped_compiled_two : swapped.compiled 2 = swapWord := by rfl

private def basisChart : Basis Physical ≃ (Qubit × Qubit) :=
  (wireBasisEquiv wireChart).trans twoBasisEquiv

private theorem swap_pair_matrix :
    relocate basisChart (cliffordCircuitMatrix swapWord) =
      (fun a b : Qubit × Qubit => if a.1=b.2 ∧ a.2=b.1 then 1 else 0) := by
  unfold basisChart
  rw [← relocate_trans,← cliffordWord_map_equiv wireChart swapWord,
    ← ofCliffordWord_matrix]
  have hw : (swapWord.map (CliffordGate.map wireChart.toEmbedding)).map ofCliffordGate =
      SixBirdsBH.Decoding.Status.Source.swapWord := by rfl
  rw [hw]
  exact SixBirdsBH.Decoding.Status.Source.swap_word_pair

private theorem swap_zero_density :
    (basisState (zeroWord Physical)).encode (cliffordCircuitMatrix swapWord)
      (cliffordCircuit_isClifford swapWord).1 = basisState (zeroWord Physical) := by
  apply density_reindex_injective basisChart
  rw [density_reindex_encode]
  have hz : basisChart (zeroWord Physical) = (0,0) := rfl
  simp only [basisState_reindex,hz]
  apply density_ext
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Density.encode,swap_pair_matrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,basisState,Density.pure,Matrix.vecMulVec]

/-- Original conditioned classical baseline, with its actual trivial external
register. This is not the Bell-diary source used by the coherent criterion. -/
def baseline := classicalScheduleInitial (D:=Fin 1) (Z:=Fin 1)
  (fun _ => false) (fun _ : Fin 0 => false)

private theorem swapped_baseline (c : EvaporationClock 2) :
    swapped.state baseline c.val = baseline := by
  unfold baseline classicalScheduleInitial
  simp only [classical_zero_state]
  rw [LegalSchedule.state_tensor]
  congr 1
  apply density_ext
  change swapped.cumulative c.val * (basisState (zeroWord Physical)).matrix *
    (swapped.cumulative c.val)ᴴ = (basisState (zeroWord Physical)).matrix
  rw [← swapped.compiled_matrix]
  fin_cases c
  · simp [LegalSchedule.compiled,cliffordCircuitMatrix]
  · rw [swapped_compiled_one]
    exact congrArg Density.matrix swap_zero_density
  · rw [swapped_compiled_two]
    exact congrArg Density.matrix swap_zero_density

/-- Stronger than equality of a rank histogram: every actual physical cut
has the same complete reduced matrix, entropy and matrix rank at every clock. -/
theorem baseline_every_clock_cut (c : EvaporationClock 2) (A : Finset Physical) :
    selectedDensity A (idle.state baseline c.val) = selectedDensity A (swapped.state baseline c.val) ∧
    renyiTwoBits (selectedDensity A (idle.state baseline c.val)) =
      renyiTwoBits (selectedDensity A (swapped.state baseline c.val)) ∧
    Matrix.rank (selectedDensity A (idle.state baseline c.val)).matrix =
      Matrix.rank (selectedDensity A (swapped.state baseline c.val)).matrix := by
  have hi : idle.state baseline c.val = baseline := SixBirdsBH.Examples.idle_state order _ _
  have hs := swapped_baseline c
  have he := congrArg (selectedDensity A) (hi.trans hs.symm)
  refine ⟨he,congrArg renyiTwoBits he,?_⟩
  exact congrArg (fun M : CMatrix (Basis (Selected A)) (Basis (Selected A)) => Matrix.rank M)
    (congrArg Density.matrix he)

/-- Actual original minima, earned from successful finite coordinate checks
and ALL smaller-subset exclusions. The coherent success API retains Ref and
the original formation environment; no entropy-to-decoder implication is used. -/
theorem different_actual_budgets_at_one :
    descriptiveBudget idle 1 = 0 ∧ operationalBudget idle 1 = 0 ∧ coherentBudget idle 1 = 0 ∧
    descriptiveBudget swapped 1 = 1 ∧ operationalBudget swapped 1 = 1 ∧ coherentBudget swapped 1 = 1 := by
  have hiC := original_classical_minimum idle (1 : EvaporationClock 2) ∅
    (by unfold LegalInterior; decide) (by decide) (by
      intro K hK hcard
      simp only [Finset.card_empty] at hcard
      omega)
  have hiQ := original_coherent_minimum idle (1 : EvaporationClock 2) ∅
    (by unfold LegalInterior; decide) (by decide) (by
      intro K hK hcard
      simp only [Finset.card_empty] at hcard
      omega)
  have hsC := original_classical_minimum swapped (1 : EvaporationClock 2) {blank}
    (by unfold LegalInterior; decide) (by decide) (by
      intro K hK hcard
      have hz : K.card=0 := by
        simp only [Finset.card_singleton] at hcard
        omega
      have he : K=∅ := Finset.card_eq_zero.mp hz
      subst K
      decide)
  have hsQ := original_coherent_minimum swapped (1 : EvaporationClock 2) {blank}
    (by unfold LegalInterior; decide) (by decide) (by
      intro K hK hcard
      have hz : K.card=0 := by
        simp only [Finset.card_singleton] at hcard
        omega
      have he : K=∅ := Finset.card_eq_zero.mp hz
      subst K
      decide)
  exact ⟨by simpa using hiC.1,by simpa using hiC.2,by simpa using hiQ,
    by simpa using hsC.1,by simpa using hsC.2,by simpa using hsQ⟩

end SixBirdsBH.Recovery.RankCountercontrol
