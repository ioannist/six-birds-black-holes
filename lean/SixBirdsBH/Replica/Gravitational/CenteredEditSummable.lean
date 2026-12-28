import SixBirdsBH.Replica.Gravitational.CenteredEditClosed

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


variable {A R B S : ℕ → Coupling D} {a r b e : Coupling D}

variable {α : ℕ → ℝ}

theorem finite_sum (h : ∀ i, Stable (A i) (R i) (B i) (S i) (α i) δ) (k : ℕ) :
    Stable (∑ i ∈ Finset.range k, A i) (∑ i ∈ Finset.range k, R i)
      (∑ i ∈ Finset.range k, B i) (∑ i ∈ Finset.range k, S i)
      (∑ i ∈ Finset.range k, α i) δ := by
  induction k with
  | zero => simpa only [Finset.range_zero,Finset.sum_empty] using stable_zero D δ
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (h k)

/-- Simultaneous convergence on the four evaluations follows from
the coefficient bound, including the localized trace tests. -/
theorem stable_series (hs : Summable α) (hδ : 0 ≤ δ)
    (h : ∀ i, Stable (A i) (R i) (B i) (S i) (α i) δ) :
    Stable (∑' i, A i) (∑' i, R i) (∑' i, B i) (∑' i, S i) (∑' i, α i) δ := by
  have ha : Summable A := .of_norm_bounded hs fun i => (h i).base.live
  have hr : Summable R := .of_norm_bounded hs fun i => (h i).base.ref
  have hb : Summable B := .of_norm_bounded hs fun i => (h i).edit.live
  have he : Summable S := .of_norm_bounded hs fun i => (h i).edit.ref
  refine Stable.limit ha.hasSum.tendsto_sum_nat hr.hasSum.tendsto_sum_nat
    hb.hasSum.tendsto_sum_nat he.hasSum.tendsto_sum_nat (fun k => ?_)
  exact (finite_sum h k).weaken hδ (hs.sum_le_tsum _ (fun i _ => (h i).base.nn))

theorem near_series (hs : Summable α) (hδ : 0 ≤ δ)
    (h : ∀ i, Near (A i) (R i) (α i) δ) :
    Near (∑' i, A i) (∑' i, R i) (∑' i, α i) δ := by
  have ha : Summable A := .of_norm_bounded hs fun i => (h i).live
  have hr : Summable R := .of_norm_bounded hs fun i => (h i).ref
  refine Near.limit ha.hasSum.tendsto_sum_nat hr.hasSum.tendsto_sum_nat (fun k => ?_)
  have hf : Near (∑ i ∈ Finset.range k, A i) (∑ i ∈ Finset.range k, R i)
        (∑ i ∈ Finset.range k, α i) δ := by
    induction k with
    | zero => simpa only [Finset.range_zero,Finset.sum_empty] using (stable_zero D δ).base
    | succ k ih => simp only [Finset.sum_range_succ]; exact ih.add (h k)
  exact hf.weaken hδ (hs.sum_le_tsum _ (fun i _ => (h i).nn))

#print axioms near_series
#print axioms finite_sum
#print axioms stable_series
end SixBirdsBH.Replica.Gravitational.CenteredEdit
