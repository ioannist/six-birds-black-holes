import SixBirdsBH.Replica.Gravitational.ThermalUVCompact
import SixBirdsBH.Replica.Gravitational.ThermalUVFrequency
import SixBirdsBH.Replica.Gravitational.EditedReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock hiding unitCost window prior weight
open TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

variable {ι : Type*} {p : Filter ι} [p.NeBot] [p.IsCountablyGenerated]
variable {ls : ι → ℝ}

variable {S : ι → Setup}

namespace Family
variable (hpath : Family S p Φ β g Ω T J) (f : Payoffs)
include hpath

open MarkedLimit.Edited
variable (c : ∀ i, Mesh (S i).T)
  {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  {A : ∀ i, Actions (S i).l (Y i)}
  (bey : BeyTheorem24)
  (nativeSource : ∀ i, Native (S i).h (A i))
  (sorted : ∀ i j, Monotone (oldGrid (S i).l (S i).R ((S i).n j)))
  (words : ∀ i, SourceWords (S i).h (S i).R (S i).n (A i).mass)
include bey nativeSource sorted words

/-- The selected source, then the regulator, with the time limit at
every finite size taken first. The same number B i works for every
side, with no passage to a measured state before its own Born test. -/
theorem recorded (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) :
    ∃ B : ι → ℝ, Tendsto B p (𝓝 (answer (continuum g Φ hpath.bath_pos) f Φ β J T)) ∧
      (∀ i, Tendsto ((S i).prediction ((S i).books f)) atTop (𝓝 (B i))) ∧
      ∀ i, ∀ v : Side,
        (∀ d, Tendsto (raw (S i) v (c i) f d) atTop (𝓝 (nextMean (S i) v f d))) ∧
        Tendsto ((S i).onSizes (raw (S i) v (c i) f)) ordered (𝓝 (B i)) ∧
        Tendsto (fun j => nextMean (S i) v f ((S i).n j)) atTop (𝓝 (B i)) := by
  have H (i) := Edited.from_words (S i) (c i) bey (nativeSource i) (sorted i) (words i)
  choose B hb hv using fun i => (H i).2.1 f F hF hf
  exact ⟨B,hpath.complete f hF hf (fun i => (H i).1) hb,hb,hv⟩

theorem populations (φ : C(ℝ,ℝ)) (hF : 0 ≤ F) (hf : ∀ x, |φ x| ≤ F) :
    ∃ B : ι → ℝ,
      Tendsto B p (𝓝 (answer (continuum g Φ hpath.bath_pos) (finalTest φ) Φ β J T)) ∧
      ∀ i, ∀ v : Side,
        (∀ d, Tendsto (terminal (S i) v (c i) φ d) atTop
          (𝓝 (nextMean (S i) v (finalTest φ) d))) ∧
        Tendsto ((S i).onSizes (terminal (S i) v (c i) φ)) ordered (𝓝 (B i)) ∧
        Tendsto (fun j => nextMean (S i) v (finalTest φ) ((S i).n j)) atTop (𝓝 (B i)) := by
  have H (i) := Edited.from_words (S i) (c i) bey (nativeSource i) (sorted i) (words i)
  choose B hb hv using fun i => (H i).2.2 φ F hF hf
  exact ⟨B,hpath.complete (finalTest φ) hF (fun k z => hf _) (fun i => (H i).1) hb,hv⟩

end Family

#print axioms Family.recorded
#print axioms Family.populations
end SixBirdsBH.Replica.Gravitational.ThermalUV
