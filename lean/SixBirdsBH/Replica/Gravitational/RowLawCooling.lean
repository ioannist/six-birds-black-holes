import SixBirdsBH.Replica.Gravitational.RowLawReturn
import SixBirdsBH.Replica.Gravitational.QuenchedReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit BohrThermalEmissionContinuumReturn
open Quenched
open ThermalUV BohrBeyEquilibrium BohrBeyRigidity MarkedLimit MarkedLimit.Edited
set_option maxHeartbeats 1300000
variable {Φ β g Ω T F : ℝ} {J : Band}
variable {ι : Type*} {p : Filter ι} [p.NeBot] [p.IsCountablyGenerated]
variable {S : ι → Setup}

theorem actual_rows (s : Setup) (L : Laboratory s.l) :
    DeterministicRows s.h (assign s L).R (assign s L).n :=
  frozen_rows s.h L.frozen L.size

variable (hpath : Family S p Φ β g Ω T J) (L : ∀ i, Laboratory (S i).l)
variable (f : Payoffs) (c : ∀ i, Mesh (S i).T) (bey : BeyTheorem24)
include hpath bey

/-- All three sides with the actual laboratory. L may be chosen
as fun i => original (S i).h independently of every readout. -/
theorem recorded (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) :
    ∃ B : ι → ℝ, Tendsto B p (𝓝 (answer (continuum g Φ hpath.bath_pos) f Φ β J T)) ∧
      (∀ i, Tendsto ((experiments S L i).prediction ((experiments S L i).books f)) atTop (𝓝 (B i))) ∧
      ∀ i, ∀ v : Side,
        (∀ d, Tendsto (Edited.raw (experiments S L i) v (c i) f d) atTop (𝓝 (nextMean (experiments S L i) v f d))) ∧
        Tendsto ((experiments S L i).onSizes (Edited.raw (experiments S L i) v (c i) f)) MarkedLimit.ordered (𝓝 (B i)) ∧
        Tendsto (fun j => nextMean (experiments S L i) v f ((experiments S L i).n j)) atTop (𝓝 (B i)) := by
  choose B hb hv using fun i => Edited.joint (experiments S L i) (c i) f bey
    (actual_rows (S i) (L i)) hF hf
  exact ⟨B,(consistent hpath L).complete f hF hf (fun i =>
    (experiments S L i).no_loss (c i) bey (actual_rows (S i) (L i))) hb,hb,hv⟩

theorem populations (φ : C(ℝ,ℝ)) (hF : 0 ≤ F) (hf : ∀ x, |φ x| ≤ F) :
    ∃ B : ι → ℝ,
      Tendsto B p (𝓝 (answer (continuum g Φ hpath.bath_pos) (finalTest φ) Φ β J T)) ∧
      ∀ i, ∀ v : Side,
        (∀ d, Tendsto (terminal (experiments S L i) v (c i) φ d) atTop
          (𝓝 (nextMean (experiments S L i) v (finalTest φ) d))) ∧
        Tendsto ((experiments S L i).onSizes (terminal (experiments S L i) v (c i) φ)) MarkedLimit.ordered (𝓝 (B i)) ∧
        Tendsto (fun j => nextMean (experiments S L i) v (finalTest φ) ((experiments S L i).n j)) atTop (𝓝 (B i)) := by
  choose B hb hv using fun i => Edited.population (experiments S L i) (c i) bey
    (actual_rows (S i) (L i)) φ hF hf
  exact ⟨B,(consistent hpath L).complete (finalTest φ) hF (fun _ _ => hf _) (fun i =>
    (experiments S L i).no_loss (c i) bey (actual_rows (S i) (L i))) hb,hv⟩

#print axioms actual_rows
#print axioms recorded
#print axioms populations
end SixBirdsBH.Replica.Gravitational.Pinch
