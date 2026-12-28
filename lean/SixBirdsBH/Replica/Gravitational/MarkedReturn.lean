import SixBirdsBH.Replica.Gravitational.MarkedPopulation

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
namespace Setup
variable (s : Setup) (c : Mesh s.T)

def total : Payoffs := fun _ => 1

theorem ones (j : ℕ) (e : ℝ) (r : Tape (c.N j)) :
    s.full c (s.books total) j e r = 1 := by
  rw [full_eq]
  let k := events r
  let z := blank s.radius_pos k e
  change inspect s.T (c.δ j) (put s.radius_pos k) ((total k).comp (boundedView s.radius k))
    (c.N j) (events r) z r = 1
  rw [decoded]
  rfl

theorem unit_path (j d : ℕ) (hd : 0 < d) (w : Sample) :
    s.P (c.δ j) (s.full c (s.books total) j) d w = 1 := by
  have he (e) : s.full c (s.books total) j e = (fun _ => 1) := funext (s.ones c j e)
  unfold P jointPath
  simp_rw [he]
  have hx (i : Fin d) : bohrPathRecordExpectation (s.E d w) (s.B d w) s.g s.Ω
      (c.δ j) (pureAt i) (c.N j) (fun _ => 1) = 1 :=
    read_unit _ _ _ _ s.hΩ _ _
  simp only [hx,mul_one]
  exact (normalized _ _ _).2 hd

include c in
theorem no_loss (bey : BeyTheorem24) (hr : DeterministicRows s.h s.R s.n) :
    Tendsto (s.prediction (s.books total)) atTop (𝓝 1) := by
  obtain ⟨B,hB,hp,_⟩ := s.all_laws c (s.books total) bey hr zero_le_one
    (s.book_bound total zero_le_one (by intro k x; simp [total]))
  have he : Tendsto (s.classicalLaw c (s.books total)) ordered (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq,ordered,eventually_curry_iff]
    filter_upwards [s.hn.eventually (eventually_ge_atTop 1)] with i hi
    refine .of_forall fun j => ?_
    change 1 = ∫ w, s.P (c.δ j) (s.full c (s.books total) j) (s.n i) w ∂s.μ (s.n i)
    simp [s.unit_path c j (s.n i) hi]
  rwa [tendsto_nhds_unique hp he] at hB

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Actions s.l Y}

/-- The fixed-q statement leaves precisely the microscopic and spectral
applications of the frozen row theorem separate. No premise about
emission rows, their propagation, the count tail or the priors. -/
theorem law_from_words (bey : BeyTheorem24)
    (nativeSource : Native s.h A)
    (orderedSlots : ∀ j, Monotone (oldGrid s.l s.R (s.n j)))
    (words : SourceWords s.h s.R s.n A.mass) :
    Tendsto (s.prediction (s.books total)) atTop (𝓝 1) ∧
    (∀ (f : Payoffs) (M : ℝ), 0 ≤ M → (∀ k x, |f k x| ≤ M) →
      ∃ B, Tendsto (s.prediction (s.books f)) atTop (𝓝 B) ∧
        Tendsto (s.recorded c f) ordered (𝓝 B)) ∧
    (∀ (f : C(ℝ,ℝ)) (M : ℝ), 0 ≤ M → (∀ x, |f x| ≤ M) →
      ∃ B, Tendsto (s.prediction (s.books (finalTest f))) atTop (𝓝 B) ∧
        Tendsto (s.population c f) ordered (𝓝 B)) := by
  have hr := nativeSource.rows s.hn orderedSlots words
  exact ⟨s.no_loss c bey hr,fun f _ => s.recorded_limit c f bey hr,
    fun f _ => s.pop_limit c bey hr f⟩

end Setup

#print axioms Setup.ones
#print axioms Setup.unit_path
#print axioms Setup.no_loss
#print axioms Setup.law_from_words
end SixBirdsBH.Replica.Gravitational.MarkedLimit
