import SixBirdsBH.Replica.Gravitational.MarkedIteration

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
variable {h : 0 < l} {ha : 0 < a} {R : ∀ d, Reference d}
  {P : (p : ℕ × Sample) → Score H (Fin p.1)} {V : Score H (Cell l)}


theorem close_zero (bey : BeyTheorem24) (ha : 0 < a) (hn : Tendsto n atTop atTop)
    (hr : DeterministicRows h R n) (hT : 0 ≤ T) (g Φ : ℝ) (hΩ : 0 < Ω)
    (W : Writer H) (f : C(H, ℝ)) :
    Close h ha n T (fun p => (actual h ha g Φ hΩ R p).head T W f 0)
      ((native h g Φ hΩ).head T W f 0) := by
  intro ε hε
  obtain ⟨η,hη,heu⟩ := shrink (T*‖f‖) hε
  filter_upwards [(hazard_limit bey ha hn hr g Φ hΩ).eventually_lt_const hη] with p hj
  let B := actual h ha g Φ hΩ R p
  let A := native h g Φ hΩ
  let x := here h (a := a) p
  let b := fun i => |B.hazard i-A.hazard (x i)|
  refine ⟨fun i => T*‖f‖ * b i,fun i => by unfold b; positivity,?_,?_⟩
  · rw [mul_avg]
    exact (mul_le_mul_of_nonneg_left hj.le (by positivity : 0 ≤ T * ‖f‖)).trans heu
  intro t ht z i
  have he := survival_change ht.1 ht.2 (B.haz_nn i) (A.haz_nn (x i))
    (x := f z) (y := f z) (M := ‖f‖) (f.norm_coe_le_norm z)
  rw [sub_self,abs_zero,zero_add] at he
  exact he

/-- At fixed q each finite emission count is taken to the actual Mehler
jump expansion. The same exceptional envelopes work for every time and
memory. The first limit in the physical clock is kept separate. -/
theorem heads (bey : BeyTheorem24) (ha : 0 < a) (hn : Tendsto n atTop atTop)
    (hr : DeterministicRows h R n) (hT : 0 ≤ T) (g Φ : ℝ) (hΩ : 0 < Ω)
    (W : Writer H) (f : C(H, ℝ)) (k : ℕ) :
    Close h ha n T (fun p => (actual h ha g Φ hΩ R p).head T W f k)
      ((native h g Φ hΩ).head T W f k) := by
  induction k with
  | zero => exact close_zero bey ha hn hr hT g Φ hΩ W f
  | succ k ih =>
    simp only [Jump.head]
    exact (ih.transfer bey hn hr g Φ hΩ W k).evolve bey hn hr hT g Φ hΩ

#print axioms close_zero
#print axioms heads
end SixBirdsBH.Replica.Gravitational.MarkedLimit
