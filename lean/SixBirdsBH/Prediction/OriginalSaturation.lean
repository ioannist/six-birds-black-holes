import SixBirdsBH.Limits.EarlyClassical.Source
import SixBirdsBH.Prediction.ScheduleSaturation

/-! UNCHECKED until focused receipt. ONE genuine least-Saturated-time adapter
on 0..n, retaining terminal quantum saturation. Original threshold n-t+q-1. -/
noncomputable section
namespace SixBirdsBH.Prediction.OriginalSaturation
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction

/-- One mathematical minimum shared by the original classical and quantum
sources; existence is earned by the named source wrappers below. -/
def saturationTime (n q : ℕ) (s : ℕ→ℝ)
    (hex:∃t,t≤n ∧ Saturated n q s t) : ℕ := Nat.find hex

theorem saturationTime_spec (n q : ℕ) (s : ℕ→ℝ)
    (hex:∃t,t≤n ∧ Saturated n q s t) :
    saturationTime n q s hex≤n ∧ Saturated n q s (saturationTime n q s hex) := Nat.find_spec hex

theorem saturationTime_le (n q : ℕ) (s : ℕ→ℝ)
    (hex:∃t,t≤n ∧ Saturated n q s t) (t : ℕ) (ht:t≤n) (hs:Saturated n q s t) :
    saturationTime n q s hex≤t := Nat.find_min' hex ⟨ht,hs⟩

theorem saturationTime_minimal (n q : ℕ) (s : ℕ→ℝ)
    (hex:∃t,t≤n ∧ Saturated n q s t) (t : ℕ) (ht:t<saturationTime n q s hex) :
    ¬Saturated n q s t := by
  intro hs
  exact Nat.not_le_of_lt ht (saturationTime_le n q s hex t
    (le_trans (Nat.le_of_lt ht) (saturationTime_spec n q s hex).1) hs)

theorem saturationTime_gt_iff_no_earlier (n q : ℕ) (s : ℕ→ℝ)
    (hex:∃t,t≤n ∧ Saturated n q s t) (t : ℕ) (ht:t≤n) :
    t<saturationTime n q s hex ↔ ∀u,u≤t→¬Saturated n q s u := by
  constructor
  · intro h u hu
    exact saturationTime_minimal n q s hex u (lt_of_le_of_lt hu h)
  · intro h
    by_contra hn
    exact h (saturationTime n q s hex) (Nat.le_of_not_gt hn)
      (saturationTime_spec n q s hex).2

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z≃Fin n}

theorem actual_classical_bounded_exists (S : LegalSchedule order) (hn:0<n)
    (d : D→Bool) (f : F→Bool) :
    ∃t,t≤n ∧ Saturated n 0 (S.entropy (classicalScheduleInitial d f)) t := by
  obtain ⟨t,ht,hs⟩ := classical_saturation_exists hn
    (S.entropy_nonneg (classicalScheduleInitial d f) (n-1))
  exact ⟨t,Nat.le_of_lt ht,hs⟩

def classicalSaturationTime (S : LegalSchedule order) (hn:0<n)
    (d : D→Bool) (f : F→Bool) : ℕ :=
  saturationTime n 0 (S.entropy (classicalScheduleInitial d f)) (actual_classical_bounded_exists S hn d f)

theorem classicalSaturationTime_spec (S : LegalSchedule order) (hn:0<n)
    (d : D→Bool) (f : F→Bool) :
    classicalSaturationTime S hn d f<n ∧
      Saturated n 0 (S.entropy (classicalScheduleInitial d f)) (classicalSaturationTime S hn d f) := by
  obtain ⟨t,ht,hs⟩ := classical_saturation_exists hn
    (S.entropy_nonneg (classicalScheduleInitial d f) (n-1))
  exact ⟨lt_of_le_of_lt (saturationTime_le _ _ _ _ t (Nat.le_of_lt ht) hs) ht,
    (saturationTime_spec _ _ _ (actual_classical_bounded_exists S hn d f)).2⟩

theorem classicalSaturationTime_minimal (S : LegalSchedule order) (hn:0<n)
    (d : D→Bool) (f : F→Bool) (t : ℕ) (ht:t<classicalSaturationTime S hn d f) :
    ¬Saturated n 0 (S.entropy (classicalScheduleInitial d f)) t :=
  saturationTime_minimal _ _ _ _ t ht

theorem actual_quantum_bounded_exists (S : LegalSchedule order) (f : F→Bool) :
    ∃t,t≤n ∧ Saturated n (Fintype.card D) (S.entropy (quantumScheduleInitial f)) t :=
  quantum_saturation_exists (quantum_schedule_terminal S f)

def quantumSaturationTime (S : LegalSchedule order) (f : F→Bool) : ℕ :=
  saturationTime n (Fintype.card D) (S.entropy (quantumScheduleInitial f))
    (actual_quantum_bounded_exists S f)

theorem quantumSaturationTime_spec (S : LegalSchedule order) (f : F→Bool) :
    quantumSaturationTime S f≤n ∧ Saturated n (Fintype.card D)
      (S.entropy (quantumScheduleInitial f)) (quantumSaturationTime S f) :=
  saturationTime_spec _ _ _ _

#print axioms SixBirdsBH.Prediction.OriginalSaturation.saturationTime_spec
#print axioms SixBirdsBH.Prediction.OriginalSaturation.saturationTime_minimal
#print axioms SixBirdsBH.Prediction.OriginalSaturation.saturationTime_gt_iff_no_earlier
#print axioms SixBirdsBH.Prediction.OriginalSaturation.classicalSaturationTime_spec
#print axioms SixBirdsBH.Prediction.OriginalSaturation.quantumSaturationTime_spec
end SixBirdsBH.Prediction.OriginalSaturation

namespace SixBirdsBH.Limits.EarlyClassical
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Prediction.OriginalSaturation
variable {Z : Type*} [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : EarlyWires Z≃Fin n}

/-- The actual radiation ceiling forces the genuine original minimum≥r. -/
theorem classicalSaturationTime_even_lower (S : LegalSchedule order) (hn:0<n)
    (r : ℕ) (hnr:n=2*r) (d : Unit→Bool) (f : Fin 0→Bool) :
    r≤classicalSaturationTime S hn d f := by
  by_contra h
  have hlt : classicalSaturationTime S hn d f<r := Nat.lt_of_not_ge h
  have hspec := classicalSaturationTime_spec S hn d f
  have hu := S.entropy_le_radiation (classicalScheduleInitial d f)
    (classicalSaturationTime S hn d f) (Nat.le_of_lt hspec.1)
  have hs : (n : ℝ)-(classicalSaturationTime S hn d f : ℝ)-1≤
      S.entropy (classicalScheduleInitial d f) (classicalSaturationTime S hn d f) := by
    simpa only [Saturated,Nat.cast_zero,add_zero] using hspec.2
  have hr : (classicalSaturationTime S hn d f : ℝ)+1≤(r : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hlt)
  have hnr' : (n : ℝ)=2*(r : ℝ) := by exact_mod_cast hnr
  linarith

theorem supported_witness_budget_zero (S : LegalSchedule order) (c : EvaporationClock n)
    (b : Z→Bool) (hs:(pauliAfter (S.compiled c.val) (witnessPauli b)).binary∈
      supportedOn (accessSet (order:=order) c ∅)) : operationalBudget S c=0 := by
  rw [←classical_budgets_equal,descriptiveBudget_zero_iff]
  exact supported_witness_classical_success S c b hs

theorem supported_witness_early_actual_times (S : LegalSchedule order) (hn:0<n)
    (r : ℕ) (hnr:n=2*r) (c : EvaporationClock n) (hc:c.val<r)
    (b : Z→Bool) (hs:(pauliAfter (S.compiled c.val) (witnessPauli b)).binary∈
      supportedOn (accessSet (order:=order) c ∅)) (d : Unit→Bool) (f : Fin 0→Bool) :
    operationalCollapseTime S<classicalSaturationTime S hn d f := by
  exact lt_of_lt_of_le (lt_of_le_of_lt (operationalCollapseTime_le S c
    (supported_witness_budget_zero S c b hs)) hc)
    (classicalSaturationTime_even_lower S hn r hnr d f)

#print axioms classicalSaturationTime_even_lower
#print axioms supported_witness_budget_zero
#print axioms supported_witness_early_actual_times
end SixBirdsBH.Limits.EarlyClassical
