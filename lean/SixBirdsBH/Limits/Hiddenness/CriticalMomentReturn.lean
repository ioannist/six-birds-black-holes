import SixBirdsBH.Limits.Hiddenness.CriticalMagnitude
import SixBirdsBH.Limits.Hiddenness.NativeHighMomentTail

/-!
Actual raw native centered squares and deterministic original-bin gaps imply
the original all-clock hiddenness magnitude bound. Neither a small-CD event
nor a per-input probability bound is an input to these final returns.

The explicit Haar fourth-copy variance, parity/half-bin gap and inherited
native tensor-error applicability are supplied by the separate written
source derivation; no new kernel Haar/tensor formalization is claimed here.
-/
noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Limits.Hiddenness.CriticalMomentReturn

attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation
open NativeWordSource NativeRows NativeBinReturn NativeHighMomentTail CriticalMagnitude
open PurityProfileBound UniformPurity

variable {D F B : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype B] [DecidableEq B]
  [Nonempty (ClassicalWires D F B)] {n : ℕ}

theorem classical_bin_tail_of_square (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F B ≃ Fin (n+1)) (L : ℕ) (depth : Fin n→ℕ)
    (c : EvaporationClock (n+1)) (l : ClassicalCatalog D F)
    (target : Fin ((n+1)*j+1)) (μ a e : ℝ) (ha : 0<a)
    (hgap : ∀ h : NativeHistory order L depth,
      classicalIndex j hj order h c l≠target → a≤|classicalPurity order h c l-μ|)
    (hsquare : classicalCenteredMoment order L depth c l μ 1≤e*a^2) :
    eventMass (nativeHistoryLaw order L depth) (fun h=>
      classicalIndex j hj order h c l≠target)≤e := by
  have hm := classical_centered_markov order L depth c l μ a ha 1 (by decide)
  norm_num only [mul_one] at hm
  exact ((finite_event_mass_mono (nativeHistoryLaw order L depth) _ _ hgap).trans hm).trans
    ((div_le_iff₀ (pow_pos ha 2)).mpr hsquare)

theorem quantum_bin_tail_of_square (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F B ≃ Fin (n+1)) (L : ℕ) (depth : Fin n→ℕ)
    (c : EvaporationClock (n+1)) (f : F→Bool)
    (target : Fin ((n+1)*j+1)) (μ a e : ℝ) (ha : 0<a)
    (hgap : ∀ h : NativeHistory order L depth,
      quantumIndex j hj order h c f≠target → a≤|quantumPurity order h c f-μ|)
    (hsquare : quantumCenteredMoment order L depth c f μ 1≤e*a^2) :
    eventMass (nativeHistoryLaw order L depth) (fun h=>
      quantumIndex j hj order h c f≠target)≤e := by
  have hm := quantum_centered_markov order L depth c f μ a ha 1 (by decide)
  norm_num only [mul_one] at hm
  exact ((finite_event_mass_mono (nativeHistoryLaw order L depth) _ _ hgap).trans hm).trans
    ((div_le_iff₀ (pow_pos ha 2)).mpr hsquare)

/-- Actual conditioned-classical raw squared purity fluctuation and a
deterministic bin-gap return, followed by catalogue averaging and clock union. -/
theorem classical_original_from_centered_squares (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F B ≃ Fin (n+1)) (L : ℕ) (depth : Fin n→ℕ)
    (target : EvaporationClock (n+1)→Fin ((n+1)*j+1))
    (μ a : EvaporationClock (n+1)→ℝ) (e : ℝ)
    (ha : ∀ c, 0<a c)
    (hgap : ∀ c l (h : NativeHistory order L depth),
      classicalIndex j hj order h c l≠target c → a c≤|classicalPurity order h c l-μ c|)
    (hsquare : ∀ c l, classicalCenteredMoment order L depth c l (μ c) 1≤e*(a c)^2)
    (η : ℝ) (hη : 0<η) (hηhalf : η≤1/2) :
    eventMass (nativeHistoryLaw order L depth) (fun h=>∃ c,
      ENNReal.ofReal (entropyAllowance ((n+2)*((n+1)*j+1)) η) <
        classicalCD j hj order h c)≤(n+2 : ℝ)*e/η := by
  apply classical_original_magnitude_tail j hj order L depth target e ?_ η hη hηhalf
  intro c l
  exact classical_bin_tail_of_square j hj order L depth (nextClock c) l
    (target (nextClock c)) (μ (nextClock c)) (a (nextClock c)) e
    (ha _) (hgap _ l) (hsquare _ l)

/-- The actual formation-conditioned quantum input retains its external Ref.
No averaging of formation density precedes the entropy/purity calculation. -/
theorem quantum_original_from_centered_squares (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F B ≃ Fin (n+1)) (L : ℕ) (depth : Fin n→ℕ)
    (target : EvaporationClock (n+1)→Fin ((n+1)*j+1))
    (μ a : EvaporationClock (n+1)→ℝ) (e : ℝ)
    (ha : ∀ c, 0<a c)
    (hgap : ∀ c f (h : NativeHistory order L depth),
      quantumIndex j hj order h c f≠target c → a c≤|quantumPurity order h c f-μ c|)
    (hsquare : ∀ c f, quantumCenteredMoment order L depth c f (μ c) 1≤e*(a c)^2)
    (η : ℝ) (hη : 0<η) (hηhalf : η≤1/2) :
    eventMass (nativeHistoryLaw order L depth) (fun h=>∃ c,
      ENNReal.ofReal (entropyAllowance ((n+2)*((n+1)*j+1)) η) <
        quantumCD j hj order h c)≤(n+2 : ℝ)*e/η := by
  apply quantum_original_magnitude_tail j hj order L depth target e ?_ η hη hηhalf
  intro c f
  exact quantum_bin_tail_of_square j hj order L depth (nextClock c) f
    (target (nextClock c)) (μ (nextClock c)) (a (nextClock c)) e
    (ha _) (hgap _ f) (hsquare _ f)

#print axioms classical_bin_tail_of_square
#print axioms quantum_bin_tail_of_square
#print axioms classical_original_from_centered_squares
#print axioms quantum_original_from_centered_squares

end SixBirdsBH.Limits.Hiddenness.CriticalMomentReturn
