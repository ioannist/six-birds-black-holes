import SixBirdsBH.Replica.Gravitational.QuantumAmplitude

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
namespace Inner
variable (E : ListOf D) (B : Coupling D) (g Ω : ℝ)

def below (t : ℝ) := Finset.univ.filter fun i : Fin D => E i < t

theorem drops (i j : Fin D) (h : E j < E i) :
    (below E (E j)).card < (below E (E i)).card := by
  apply Finset.card_lt_card
  constructor
  · intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hl).2.trans h⟩
  · intro hu
    have := hu (show j ∈ below E (E i) by simp [below,h])
    simp [below] at this

theorem support (z : Fin (m+1) → Fin D) (u : BohrRadiation E m)
    (hz : ∀ l : Fin m, finiteEmissionOperations E B g Ω δ (u l)
      (z l.succ) (z l.castSucc) ≠ 0) : events (tape E u) ≤ (below E (E (z 0))).card := by
  induction m with
  | zero => simp [events]
  | succ m ih =>
    have hv := ih (Fin.tail z) (Fin.tail u) (fun l => hz l.succ)
    have he := finite_emission_entry_energy E B g Ω δ (u 0) (hz 0)
    rw [events_cons]
    change (if (u 0).map Subtype.val ≠ none then 1 else 0) + events (tape E (Fin.tail u)) ≤ _
    change E (z 0) = E (Fin.tail z 0) + emissionRadiationEnergy E (u 0) at he
    cases hx : u 0 with
    | none =>
      rw [hx] at he
      simp only [emissionRadiationEnergy,add_zero] at he
      simpa [he] using hv
    | some ω =>
      rw [hx] at he
      have hp := (mem_emission_frequencies.mp ω.prop).1
      have hd := drops E (z 0) (Fin.tail z 0) (by simp only [emissionRadiationEnergy] at he; linarith)
      simp only [Option.map_some,ne_eq,reduceCtorEq,not_false_eq_true,if_true]
      omega

/-- All coherent words with a nonzero amplitude have fewer than D emissions. -/
theorem cutoff (u : BohrRadiation E m) (i j : Fin D)
    (h : seq E B g Ω δ u j i ≠ 0) : events (tape E u) < D := by
  obtain ⟨z,hz,_,hv⟩ := witness E B g Ω δ u j i h
  refine lt_of_le_of_lt (support E B g Ω z u hv) ?_
  rw [hz]
  suffices hh : (below E (E i)).card < (Finset.univ : Finset (Fin D)).card by simpa using hh
  apply Finset.card_lt_card
  refine ⟨Finset.subset_univ _,fun ha => ?_⟩
  have hh := ha (Finset.mem_univ i)
  simp [below] at hh
end Inner

#print axioms Inner.drops
#print axioms Inner.support
#print axioms Inner.cutoff
end SixBirdsBH.Replica.Gravitational.MarkedLimit
