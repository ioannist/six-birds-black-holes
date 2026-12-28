import SixBirdsBH.Closure.Smoothness.RetimedExteriorWitness

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart
open TaggedRadiationContact OccupiedContact
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 1500
variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
variable {D S : Type}
namespace Live

open SixBirdsBH.Singularity.MatchedSource SixBirdsBH.Singularity.MatchedSource.Sphere
open SixBirdsBH.Singularity.MatchedHistory SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
open Retimed Scale
variable {E : Type} [AddCommGroup E] [Module ℝ E] {Λ Ω Y : Type}
    {l : Filter Λ} [NeBot l] {G K c k B ℓ M : ℝ} {e : Fin 8 → Envelope}
open MeasureTheory
namespace HistoryAt
variable {V : Type*} [MeasurableSpace Y]
variable (h : HistoryAt Y Ω Λ E l)

/-- Ward's identity is on the physical insertion, at every
setting. Force agreement and the sign of the compensating
variation follow from the computed source. -/
theorem ward {μ : Measure Y} {g j R : Y → Form} {p w : Y → ℝ} {κ : ℝ} (δ : V → Y → Form)
    (hi : ∀ x, j x * g x = 1) (hk : κ ≠ 0)
    (ht : ∀ v, Integrable (fun x => pairs (w x) (δ v x) (h.known h.ref x)) μ)
    (hs : ∀ v, Integrable (fun x => pairs (w x) (δ v x)
      (tensor g j R (h.known h.ref) κ p x)) μ)
    (hb : ∀ v, weak μ w (δ v) (ein g j R) = 0)
    (J : Ω → V → ℝ)
    (hw : ∀ k v, weak μ w (δ v) (h.known k) = J k v) :
    ∀ k, h.known k = h.known h.ref ∧ J k = J h.ref ∧
      ∀ v, weak μ w (δ v) (tensor g j R (h.known h.ref) κ p) = -J k v := by
  intro k
  exact ⟨h.common k h.ref,all_forces h.known h.common δ hi hk h.ref ht hs hb J hw k⟩
end HistoryAt

/-- In particular, even adding a constant multiple of g cannot
be hidden by restricting to the direction tests. -/
theorem trace_detect {g j Z : Form} (hi : j*g = 1) {r : ℝ} (hr : r ≠ 0) :
    rev g j (Z + r • g) ≠ rev g j Z := by
  have he : rev g j (Z + r • g) = rev g j Z + rev g j (r • g) := by
    rw [rev,rev,rev,Matrix.mul_add, Matrix.trace_add, add_div, add_smul]
    abel
  rw [he,sign_test hi]
  intro eq
  have hz : (-r) • g = 0 := add_left_cancel (eq.trans (add_zero _).symm)
  have hn : g ≠ 0 := by
    intro h
    rw [h,Matrix.mul_zero] at hi
    exact zero_ne_one hi
  exact (smul_ne_zero (neg_ne_zero.mpr hr) hn) hz
end Live
end Source

#print axioms Source.Live.HistoryAt.ward
#print axioms Source.Live.trace_detect
end SixBirdsBH.Closure.Smoothness.NarrowStation
