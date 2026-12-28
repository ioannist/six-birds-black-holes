import SixBirdsBH.Replica.Gravitational.MarkedJoint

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

theorem raw_sum (T δ : ℝ) (r : Tape m) :
    (∑ j ∈ Finset.range (events r), (rawSlot T δ j r).2) =
      ∑ i, (r i).getD 0 := by
  induction m with
  | zero => simp [events]
  | succ m ih =>
    rw [events_cons, Fin.sum_univ_succ]
    cases he : r 0 with
    | none =>
      simpa [he,rawSlot,Fin.tail] using ih (Fin.tail r)
    | some ω =>
      simp only [ne_eq,reduceCtorEq,not_false_eq_true,if_true,add_comm 1,Finset.sum_range_succ,
        Option.getD_some]
      have ht (j) (hj : j ∈ Finset.range (events (Fin.tail r))) :
          (rawSlot T δ j r).2 = (rawSlot T δ j (Fin.tail r)).2 := by
        have hn := (Finset.mem_range.mp hj).ne'
        rw [rawSlot,he]
        simp [hn]
      rw [Finset.sum_congr rfl ht,ih]
      have hw : rawSlot T δ (events (Fin.tail r)) r = (T-m*δ,ω) := by
        rw [rawSlot,he]; simp
      rw [hw,add_comm]
      rfl

theorem final_energy (e : ℝ) (r : Tape m) :
    trajectory e r (Fin.last m) = e - ∑ i, (r i).getD 0 := by
  induction m generalizing e with
  | zero => simp [trajectory]
  | succ m ih =>
    rw [trajectory,show Fin.last (m+1) = (Fin.last m).succ from rfl,Fin.cons_succ,ih,Fin.sum_univ_succ,sub_sub]
    rfl

def finalTest (f : C(ℝ,ℝ)) : Payoffs :=
  fun k => ⟨fun z => f (z.1 - ∑ i, (z.2 i).2),by fun_prop⟩

theorem end_read (T δ e : ℝ) (f : C(ℝ,ℝ)) (r : Tape m) :
    rawTest T δ (finalTest f) e r = f (trajectory e r (Fin.last m)) := by
  have ht := Fintype.sum_equiv (Fin.revPerm (n := events r))
    (fun i => (rawSlot T δ i.rev.val r).2) (fun i => (rawSlot T δ i.val r).2)
    (fun _ => rfl)
  simp only [rawTest,finalTest,ContinuousMap.coe_mk,ht,
    Fin.sum_univ_eq_sum_range (fun j => (rawSlot T δ j r).2),raw_sum,final_energy]

namespace Setup
variable (s : Setup) (c : Mesh s.T)

def population (f : C(ℝ,ℝ)) :=
  s.onSizes fun d j => ∫ w,
    s.Q (c.δ j) (fun e (r : Tape (c.N j)) => f (trajectory e r (Fin.last (c.N j))))
      d w ∂s.μ d

theorem pop_limit (bey : BeyTheorem24)
    (hr : DeterministicRows s.h s.R s.n) (f : C(ℝ,ℝ)) (hF : 0 ≤ F) (hf : ∀ x, |f x| ≤ F) :
    ∃ B, Tendsto (s.prediction (s.books (finalTest f))) atTop (𝓝 B) ∧
      Tendsto (s.population c f) ordered (𝓝 B) := by
  have he (m : ℕ) (δ : ℝ) : rawTest s.T δ (m := m) (finalTest f) =
      (fun e r => f (trajectory e r (Fin.last m))) := by
    funext e r
    exact end_read _ _ _ _ _
  have hx := s.recorded_limit c (finalTest f) bey hr hF (fun k z => hf _)
  simp_rw [recorded,he] at hx
  exact hx

end Setup

#print axioms raw_sum
#print axioms final_energy
#print axioms end_read
#print axioms Setup.pop_limit
end SixBirdsBH.Replica.Gravitational.MarkedLimit
