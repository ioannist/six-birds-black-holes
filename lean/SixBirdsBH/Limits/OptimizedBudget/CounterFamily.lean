import SixBirdsBH.Limits.OptimizedBudget.OriginalTails
import SixBirdsBH.Limits.OptimizedBudget.BlockRates

/-! A concrete growing ORIGINAL ensemble: one diary, no formation qubits,
40(r+1)-1 fresh blanks, observed at 10(r+1) emissions. The initial physical
normalizer and legal suffix are sampled once by the original scheduleLaw.
All bounds below concern the actual CURRENT prefix and optimized subsets.
This constructs a counterfamily to a proposed universal profile; it does not
identify a replacement limiting profile or cover other source parameters. -/
noncomputable section
namespace SixBirdsBH.Limits.OptimizedBudget.CounterFamily
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical

abbrev Diary := Fin 1
abbrev Formation := Fin 0
abbrev Blank (r : ℕ) := Fin (40*r+39)
abbrev Physical (r : ℕ) := ClassicalWires Diary Formation (Blank r)

private theorem physical_card (r : ℕ) : Fintype.card (Physical r) = 40*r+39+1 := by
  simp only [Physical,ClassicalWires,Fintype.card_sum,Diary,Formation,Blank,Fintype.card_fin]
  omega

/-- An actual emission order, with its full physical cardinality earned. -/
def order (r : ℕ) : Physical r ≃ Fin (40*r+39+1) :=
  (Fintype.equivFin (Physical r)).trans (Equiv.cast (congrArg Fin (physical_card r)))

def cut (r : ℕ) : EvaporationClock (40*r+39+1) := ⟨10*(r+1),by omega⟩

abbrev Sample (r : ℕ) := PhysicalNormalizerChannel (Physical r) × SuffixChannels (order r)

def law (r : ℕ) : FiniteLaw (Sample r) := scheduleLaw (order:=order r)

def sampled (r : ℕ) (x : Sample r) : LegalSchedule (order r) := sampledSchedule x.1 x.2

private def diaryWire (r : ℕ) : Physical r := .inl 0
private def blankWire (r : ℕ) : Physical r := .inr (.inr ⟨0,by omega⟩)

private theorem two_distinct_wires (r : ℕ) : diaryWire r ≠ blankWire r := by
  simp [diaryWire,blankWire]

theorem size_and_time (r : ℕ) :
    Fintype.card (Physical r) = 40*(r+1) ∧ (cut r).val = 10*(r+1) := by
  constructor
  · rw [physical_card]
    omega
  · rfl

theorem normalized_time (r : ℕ) :
    ((cut r).val : ℝ) / (Fintype.card (Physical r) : ℝ) = 1/4 := by
  rw [(size_and_time r).1,(size_and_time r).2]
  have hp : (0 : ℝ) < r+1 := by positivity
  push_cast
  field_simp
  <;> ring

/-- Strict positivity is derived from the actual ball's counted volume. -/
theorem ball_positive (r : ℕ) :
    0 < (ball (interiorSet (order:=order r) (cut r)) (4*(r+1))).card := by
  have hv := block_volume_lower (r+1) (Nat.succ_pos r)
  have hbase : 0 < (2327634247680 : ℕ)^(r+1) := by positivity
  have hp := hbase.trans_le hv
  rw [ball_card_volume,physical_card,interiorSet_card]
  have ht : 40*r+39+1 - (40*r+39+1-(cut r).val) = 10*(r+1) := by
    change 40*r+39+1 - (40*r+39+1-10*(r+1)) = 10*(r+1)
    omega
  rw [ht,show 40*r+39+1=40*(r+1) by omega]
  exact hp

private theorem real_nat_pow_sub_one (N : ℕ) :
    ((4^N-1 : ℕ) : ℝ) = (4 : ℝ)^N-1 := by
  rw [Nat.cast_sub (Nat.one_le_pow N 4 (by decide)),Nat.cast_pow]
  norm_num

private def finiteRate (r : ℕ) : ℝ :=
  2 / (((2^Fintype.card (Blank r) : ℕ) : ℝ) *
    (volume (40*r+39+1) (cut r).val (4*(r+1)) : ℝ) /
      ((4^(40*r+39+1)-1 : ℕ) : ℝ)) + 3 / ((4 : ℝ)^(40*r+39+1)-4)

private theorem finite_rate_bound (r : ℕ) : finiteRate r ≤ blockFailureEnvelope (r+1) := by
  have hN : 40*r+39+1 = 40*(r+1) := by omega
  have hZ : 40*r+39 = 40*(r+1)-1 := by omega
  simpa only [finiteRate,Blank,Fintype.card_fin,cut,hN,hZ,
    Nat.cast_pow,Nat.cast_ofNat,real_nat_pow_sub_one] using
    block_volume_failure_rate (r+1) (Nat.succ_pos r)

def classicalTail (r : ℕ) : ℝ :=
  eventMass (law r) (fun x => 4*(r+1) < descriptiveBudget (sampled r x) (cut r))

def operationalTail (r : ℕ) : ℝ :=
  eventMass (law r) (fun x => 4*(r+1) < operationalBudget (sampled r x) (cut r))

def coherentTail (r : ℕ) : ℝ :=
  eventMass (law r) (fun x => 8*(r+1) < coherentBudget (sampled r x) (cut r))

theorem classical_tail_bound (r : ℕ) : classicalTail r ≤ blockFailureEnvelope (r+1) := by
  have h := original_classical_budget_upper_tail (order:=order r) (by omega)
    (diaryWire r) (blankWire r) (two_distinct_wires r) (cut r) (by change 0<10*(r+1); omega)
    (4*(r+1)) (ball_positive r)
  exact h.trans (finite_rate_bound r)

theorem operational_tail_bound (r : ℕ) : operationalTail r ≤ blockFailureEnvelope (r+1) := by
  have h := original_operational_budget_upper_tail (order:=order r) (by omega)
    (diaryWire r) (blankWire r) (two_distinct_wires r) (cut r) (by change 0<10*(r+1); omega)
    (4*(r+1)) (ball_positive r)
  exact h.trans (finite_rate_bound r)

theorem coherent_tail_bound (r : ℕ) : coherentTail r ≤ 2*blockFailureEnvelope (r+1) := by
  have h := original_coherent_budget_upper_tail (order:=order r) (by omega)
    (diaryWire r) (blankWire r) (two_distinct_wires r) (cut r) (by change 0<10*(r+1); omega)
    (4*(r+1)) (ball_positive r)
  have he : 2*(4*(r+1)) = 8*(r+1) := by omega
  rw [he] at h
  calc
    coherentTail r ≤ 2*finiteRate r := by
      convert h using 1 <;> unfold finiteRate <;> ring
    _ ≤ 2*blockFailureEnvelope (r+1) :=
      mul_le_mul_of_nonneg_left (finite_rate_bound r) (by norm_num)

/-- No uniform-channel approximation is used at the initial clock. -/
theorem initial_budgets (r : ℕ) (x : Sample r) :
    descriptiveBudget (sampled r x) 0 = 1 ∧
      operationalBudget (sampled r x) 0 = 1 ∧ coherentBudget (sampled r x) 0 = 1 := by
  have h := SixBirdsBH.Limits.RecoveryFailure.original_clock_zero (order:=order r) x.1 x.2
  simpa only [Diary,Fintype.card_fin,sampled] using ⟨h.2.1,h.2.2,h.1⟩

end SixBirdsBH.Limits.OptimizedBudget.CounterFamily
