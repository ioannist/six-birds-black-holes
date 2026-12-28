import SixBirdsBH.Replica.Gravitational.MarkedTape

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
open RecordKernel

def events (r : Tape m) := (Finset.univ.filter (fun i => r i ≠ none)).card

theorem events_le (r : Tape m) : events r ≤ m := by
  simpa using Finset.card_filter_le Finset.univ (fun i => r i ≠ none)

theorem events_cons (r : Tape (m+1)) :
    events r = (if r 0 ≠ none then 1 else 0) + events (Fin.tail r) := by
  unfold events
  simp only [Finset.card_filter,Fin.sum_univ_succ]
  rfl

theorem read_events (E : ListOf D) (z : Fin (m+1) → Fin D) :
    events (bohrPathFreqRecord E z) =
      (Finset.univ.filter (fun i : Fin m => z i.succ ≠ z i.castSucc)).card := by
  unfold events
  congr 1
  ext i
  simp [bohrPathFreqRecord]

omit [CompactSpace H] in
theorem supported_count (T δ : ℝ) (W : Writer H) (f : C(H,ℝ)) (k : ℕ)
    (z : H) (r : Tape m) (hk : k ≠ events r) : inspect T δ W f m k z r = 0 := by
  induction m generalizing z k with
  | zero =>
    simp [events] at hk
    simp [inspect,hk]
  | succ m ih =>
    rw [events_cons] at hk
    rw [inspect]
    cases h : r 0 with
    | none =>
      simpa only [h,ne_eq,not_true_eq_false,if_false,zero_add] using
        (ih k z (Fin.tail r) (by simpa [h] using hk))
    | some ω =>
      cases k with
      | zero => rfl
      | succ k =>
        simp only [h,ne_eq,reduceCtorEq,not_false_eq_true,if_true] at hk
        exact ih k _ _ (by omega)

theorem path_nn (E : ListOf D) (B : Coupling D) (g : ℝ) (hΩ : 0 < Ω) (hδ : 0 ≤ δ)
    (i : Fin D) (z : Fin (m+1) → Fin D) :
    0 ≤ bohrPathLaw E B g Ω δ (pureAt i) m z := by
  refine mul_nonneg ((pure_prob i).1 _) (Finset.prod_nonneg fun j _ => ?_)
  let A := chain E B g hΩ
  have hr : 0 ≤ bohrSimpleRate E B g Ω (z j.castSucc) := by
    rw [← chain_rate E B g hΩ]; exact A.haz_nn _
  refine add_nonneg ?_ (mul_nonneg ((div_nonneg hδ (by positivity)).trans
    (bohr_tick_factor_bounds hδ hr).1) (A.positive _ _))
  split <;> positivity

theorem read_unit (E : ListOf D) (B : Coupling D) (g δ : ℝ) (hΩ : 0 < Ω)
    (m : ℕ) (i : Fin D) : readAt E B g Ω δ i (fun _ : Tape m => 1) = 1 := by
  induction m generalizing i with
  | zero => exact empty E B g Ω δ i _
  | succ m ih =>
    rw [peel]
    simp only [ih,mul_one]
    exact bohrTickPopulation_row_sum E B g hΩ δ i

#print axioms events_le
#print axioms events_cons
#print axioms read_events
#print axioms supported_count
#print axioms path_nn
#print axioms read_unit
end SixBirdsBH.Replica.Gravitational.MarkedLimit
