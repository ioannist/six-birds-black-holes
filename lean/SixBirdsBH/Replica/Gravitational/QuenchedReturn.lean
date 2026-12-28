import SixBirdsBH.Replica.Gravitational.QuenchedSelection

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


open ThermalUV BohrBeyEquilibrium BohrBeyRigidity MarkedLimit MarkedLimit.Edited
variable {Φ β g Ω T F : ℝ} {J : Band}
variable {ι : Type*} {p : Filter ι} [p.NeBot] [p.IsCountablyGenerated]
variable {S : ι → Setup}

def experiments (S : ι → Setup) (L : ∀ i, Laboratory (S i).l) :=
  fun i => assign (S i) (L i)

variable (hpath : Family S p Φ β g Ω T J) (L : ∀ i, Laboratory (S i).l)
include hpath
theorem consistent : Family (experiments S L) p Φ β g Ω T J :=
  ⟨hpath.scale,hpath.heat,hpath.strength,hpath.bath,hpath.band,hpath.pos,
   hpath.shrink,hpath.horizon⟩

variable (f : Payoffs) (c : ∀ i, Mesh (S i).T)
  {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  {A : ∀ i, Actions (S i).l (Y i)}
  {Z : ι → Type*} [∀ i, NormedRing (Z i)] [∀ i, NormedAlgebra ℝ (Z i)]
  [∀ i, StarRing (Z i)] [∀ i, StarModule ℝ (Z i)]
  (V : ∀ i, Vacuum (S i).l (Z i)) (hv : ∀ i, Represents (V i) (A i))
  (bey : BeyTheorem24)
  (nativeSource : ∀ i, Native (S i).h (A i))
include bey nativeSource hv

/-- All three sides with the actual laboratory. L may be chosen
as fun i => original (S i).h independently of every readout. -/
theorem recorded (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) :
    ∃ B : ι → ℝ, Tendsto B p (𝓝 (answer (continuum g Φ hpath.bath_pos) f Φ β J T)) ∧
      (∀ i, Tendsto ((experiments S L i).prediction ((experiments S L i).books f)) atTop (𝓝 (B i))) ∧
      ∀ i, ∀ v : Side,
        (∀ d, Tendsto (Edited.raw (experiments S L i) v (c i) f d) atTop (𝓝 (nextMean (experiments S L i) v f d))) ∧
        Tendsto ((experiments S L i).onSizes (Edited.raw (experiments S L i) v (c i) f)) MarkedLimit.ordered (𝓝 (B i)) ∧
        Tendsto (fun j => nextMean (experiments S L i) v f ((experiments S L i).n j)) atTop (𝓝 (B i)) :=
  (consistent hpath L).recorded f c bey nativeSource (fun i => grid (S i) (L i))
    (fun i => source (S i) (L i) (V i) (hv i)) hF hf

theorem populations (φ : C(ℝ,ℝ)) (hF : 0 ≤ F) (hf : ∀ x, |φ x| ≤ F) :
    ∃ B : ι → ℝ,
      Tendsto B p (𝓝 (answer (continuum g Φ hpath.bath_pos) (finalTest φ) Φ β J T)) ∧
      ∀ i, ∀ v : Side,
        (∀ d, Tendsto (terminal (experiments S L i) v (c i) φ d) atTop
          (𝓝 (nextMean (experiments S L i) v (finalTest φ) d))) ∧
        Tendsto ((experiments S L i).onSizes (terminal (experiments S L i) v (c i) φ)) MarkedLimit.ordered (𝓝 (B i)) ∧
        Tendsto (fun j => nextMean (experiments S L i) v (finalTest φ) ((experiments S L i).n j)) atTop (𝓝 (B i)) :=
  (consistent hpath L).populations c bey nativeSource (fun i => grid (S i) (L i))
    (fun i => source (S i) (L i) (V i) (hv i)) φ hF hf

#print axioms consistent
#print axioms recorded
#print axioms populations
end SixBirdsBH.Replica.Gravitational.Quenched
