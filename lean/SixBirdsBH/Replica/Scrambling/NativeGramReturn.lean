import SixBirdsBH.Replica.Scrambling.GaussianFrames
import SixBirdsBH.Replica.Scrambling.MomentChannels

/-! Execution of the selected word on a supplied finite native net and the
resulting comparison with the Haar moments of the Gaussian Gram source. -/
noncomputable section
open scoped Matrix.Norms.L2Operator
open MeasureTheory

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Limits.NativeWordSource

variable {W : Type*} [Fintype W] [DecidableEq W]

local instance nativeGramMeasurable (K : Type*) : MeasurableSpace (CMatrix K K) := borel _
local instance nativeGramBorel (K : Type*) : BorelSpace (CMatrix K K) := ⟨rfl⟩

/-- Compactness turns pointwise projective approximation by the declared
native words into a finite net of those same words. -/
theorem nativeGram_finite_net {η : ℝ}
    (approx : ∀ U : {U : CMatrix (Basis W) (Basis W) // IsEncoding U},
      ∃ (L : ℕ) (word : NativeWord W L), phaseClose η (nativeWordMatrix word) U.val) :
    ∃ (k : ℕ) (L : Fin k → ℕ) (word : (i : Fin k) → NativeWord W (L i)),
      ∀ U : {U : CMatrix (Basis W) (Basis W) // IsEncoding U},
        ∃ i, phaseClose η (nativeWordMatrix (word i)) U.val := by
  classical
  let G := {U : CMatrix (Basis W) (Basis W) // IsEncoding U}
  have hg : IsCompact {U : CMatrix (Basis W) (Basis W) | IsEncoding U} := by
    have he : {U : CMatrix (Basis W) (Basis W) | IsEncoding U} = Matrix.unitaryGroup (Basis W) ℂ := by
      ext U
      exact Matrix.mem_unitaryGroup_iff'.symm
    rw [he]
    exact isCompact_iff_compactSpace.mpr matrixUnitary_compact
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hg
  let words := Σ L : ℕ, NativeWord W L
  let ball (w : words) : Set G := {U | phaseClose η (nativeWordMatrix w.2) U.val}
  have hopen (w : words) : IsOpen (ball w) :=
    (phaseClose_open η (nativeWordMatrix w.2)).preimage continuous_subtype_val
  have hall : Set.univ ⊆ ⋃ w, ball w := by
    intro U _
    obtain ⟨L, w, hw⟩ := approx U
    exact Set.mem_iUnion.mpr ⟨⟨L, w⟩, hw⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover ball hopen hall
  let e := (Fintype.equivFin {w : words // w ∈ s}).symm
  refine ⟨_, fun i => (e i).val.1, fun i => (e i).val.2, fun U => ?_⟩
  obtain ⟨w, hw, hclose⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ U))
  obtain ⟨i, hi⟩ := e.surjective ⟨w, hw⟩
  refine ⟨i, ?_⟩
  change phaseClose η (nativeWordMatrix (e i).val.2) U.val
  rw [hi]
  exact hclose

/-- The unitary physically executed by the selected native word. -/
def nativeGramWordUnitary {k : ℕ} (L : Fin k → ℕ) (word : (i : Fin k) → NativeWord W (L i))
    (i : Fin k) : Matrix.unitaryGroup (Basis W) ℂ :=
  ⟨nativeWordMatrix (word i), Matrix.mem_unitaryGroup_iff'.mpr (native_word_isometry (word i))⟩

/-- For a prechosen operator-norm native net, one measurable phase-invariant
word selection works for every moment order. The exact diamond bound uses
the full executed word, with arbitrary finite reference sizes. -/
theorem nativeGram_moment_diamond {η : ℝ} (hη : 0 < η) {k : ℕ}
    (L : Fin k → ℕ) (word : (i : Fin k) → NativeWord W (L i))
    (cover : ∀ U : {U : CMatrix (Basis W) (Basis W) // IsEncoding U},
      ∃ i, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖nativeWordMatrix (word i) - z • U.val‖ < η) :
    ∃ choice : Matrix.unitaryGroup (Basis W) ℂ → Fin k,
      Measurable choice ∧
      (∀ U V {z : ℂ}, ‖z‖ = 1 → V.val = z • U.val → choice V = choice U) ∧
      ∀ ν : ℕ, momentChannelDiamondDistance (frameHaar (I := Basis W)) ν id
        (nativeGramWordUnitary L word ∘ choice) ≤ min 2 (2 * ν * η) := by
  obtain ⟨pick, hpick, hfirst, hphase⟩ := measurable_native_net_selector η L word cover
  let e (U : Matrix.unitaryGroup (Basis W) ℂ) : {M : CMatrix (Basis W) (Basis W) // IsEncoding M} :=
    ⟨U.val, U.property.1⟩
  have he : Measurable e := measurable_subtype_coe.subtype_mk
  let choice := pick ∘ e
  have hc : Measurable choice := hpick.comp he
  refine ⟨choice, hc, fun U V z hz heq => hphase (e U) (e V) hz heq, fun ν => ?_⟩
  haveI : IsProbabilityMeasure (frameHaar (I := Basis W)) := isProbabilityMeasure_frameHaar
  refine momentChannelAverage_diamond_bound _ ν id _ measurable_id
    ((measurable_of_countable (nativeGramWordUnitary L word)).comp hc) hη.le fun U => ?_
  obtain ⟨z, hz, hzη⟩ := (hfirst (e U)).1
  exact ⟨z, hz, hzη.le⟩

#print axioms nativeGram_moment_diamond
#print axioms nativeGram_finite_net

end SixBirdsBH.Replica.Scrambling
