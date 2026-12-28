import SixBirdsBH.SoftHair.MemoryReturn
import SixBirdsBH.SoftHair.MemoryPowers
import SixBirdsBH.SoftHair.FunctionWord
/-! The actual common CNOT/fresh-record implementation of the finite memory
interfaces. The core Catalog/Witnesses/Return/Power files remain unchanged.
All equality with the ideal completion is restricted to the prepared catalog.
The fresh input record is traced before the original schedule's suffix runs.
This is an expressly open fixed-cut control class, not the primary untouched-
environment closed-unitary schedule. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.SoftHair.MemoryCompiled
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Horizon SixBirdsBH.Architecture SixBirdsBH.Access
open SixBirdsBH.SoftHair.FunctionChannel SixBirdsBH.SoftHair.FunctionWord
open SixBirdsBH.SoftHair.MemoryCatalog SixBirdsBH.SoftHair.MemoryReturn
open SixBirdsBH.SoftHair.MemoryWitnesses MemoryMonoid

variable {K S : Type*} [Fintype K] [DecidableEq K]
  [Fintype S] [DecidableEq S] [Nonempty S]

/-- The compiled leaf replaces the ideal map only on the actual catalog.
The proof returns through the original legal preparation chart. -/
theorem compiled_catalog_return (q : K → S) (f : K → K)
    (hf : FiberPreserving q f) (h : K) :
    compiledOpenControl f (catalog q h)=catalog q (f h) := by
  rw [← catalog_original_source,← catalog_original_source]
  exact compiled_original_source_return q f hf h

theorem compiled_ideal_catalog_chart (q : K → S) (f : K → K)
    (hf : FiberPreserving q f) (h : K) :
    compiledOpenControl f (catalog q h)=nativeOpenControl f (catalog q h) := by
  rw [compiled_catalog_return q f hf,catalog_control_return q f hf]

theorem compiled_catalog_identity (q : K → S) (h : K) :
    compiledOpenControl (Transformation.identity : K → K) (catalog q h)=catalog q h :=
  compiled_catalog_return q _ (fiberPreserving_identity q) h

theorem compiled_catalog_composition (q : K → S) (f g : K → K)
    (hf : FiberPreserving q f) (hg : FiberPreserving q g) (h : K) :
    compiledOpenControl g (compiledOpenControl f (catalog q h))=
      compiledOpenControl (Transformation.comp g f) (catalog q h) := by
  rw [compiled_catalog_return q f hf,compiled_catalog_return q g hg,
    compiled_catalog_return q _ (FiberPreserving.comp hf hg)]
  rfl

theorem compiled_catalog_faithful (q : K → S) (f g : K → K)
    (hf : FiberPreserving q f) (hg : FiberPreserving q g)
    (he : ∀ h,compiledOpenControl f (catalog q h)=compiledOpenControl g (catalog q h)) : f=g := by
  funext h
  apply catalog_injective q
  simpa only [compiled_catalog_return q f hf,compiled_catalog_return q g hg] using he h

/-- The complete old radiation marginal is preserved for every physical
density, including coherent/correlated states outside the catalog. This is
locality of the actual compiled channel, not equality to the ideal completion. -/
theorem compiled_complete_old_radiation (f : K → K) (ρ : Density (Basis (K ⊕ S))) :
    radiationOfPhysical sectorEmissionOrder (Fintype.card S) (compiledOpenControl f ρ)=
      radiationOfPhysical sectorEmissionOrder (Fintype.card S) ρ :=
  compiled_old_radiation f ρ

def compiledTerminalOutput (q : K → S) (f : K → K) (ρ : Density (Basis (K ⊕ S))) :
    Density (Basis (K ⊕ S)) :=
  advancePhysical (sectorSchedule q) (Fintype.card S) (Fintype.card K) (compiledOpenControl f ρ)

/-- Original-source terminal readout after the actual control and remaining
emissions. The right side is a proved source chart, never a replay recipe. -/
theorem compiled_terminal_original_return (q : K → S) (f : K → K)
    (hf : FiberPreserving q f) (h : K) :
    compiledTerminalOutput q f (catalog q h)=
      terminalPhysicalRadiation sectorEmissionOrder (sectorSchedule q) (sectorInitial (S:=S) (f h)) := by
  rw [terminal_from_retained (sectorSchedule q) _ (Fintype.card S) (by omega),
    sector_physical_return,Nat.add_sub_cancel_left]
  unfold compiledTerminalOutput
  rw [compiled_catalog_return q f hf]
  rfl

def CompiledExteriorFutureEq (cap : ℕ) (q : K → S) (M : TransformationMonoid K) (h j : K) : Prop :=
  ∀ f : AdmittedAction M,CodeLawEq cap 2
    (compiledTerminalOutput q f (catalog q h)) (compiledTerminalOutput q f (catalog q j))

/-- Equality of actual terminal experiment laws, for all admitted words,
returns the predictive catalog exactly. The declared cap is arbitrary. -/
theorem compiled_exterior_future_iff (cap : ℕ) (q : K → S) (M : TransformationMonoid K)
    (hPreserve : FiberPreservingMonoid q M) (h j : K) :
    CompiledExteriorFutureEq cap q M h j ↔ h=j := by
  have hc : CompiledExteriorFutureEq cap q M h j ↔ ExteriorRecordFutureEq cap q M h j := by
    constructor
    · intro he f
      simpa only [compiledTerminalOutput,openTerminalOutput,
        compiled_ideal_catalog_chart q f.1 (hPreserve f.1 f.2)] using he f
    · intro he f
      simpa only [compiledTerminalOutput,openTerminalOutput,
        compiled_ideal_catalog_chart q f.1 (hPreserve f.1 f.2)] using he f
  exact hc.trans (exterior_future_iff cap q M h j)

theorem compiled_post_control_future_iff (cap : ℕ) (q : K → S) (M : TransformationMonoid K)
    (hPreserve : FiberPreservingMonoid q M) (f : AdmittedAction M) (h j : K) :
    (∀ g : AdmittedAction M,CodeLawEq cap 2
      (compiledTerminalOutput q g.1 (compiledOpenControl f.1 (catalog q h)))
      (compiledTerminalOutput q g.1 (compiledOpenControl f.1 (catalog q j)))) ↔ f.1 h=f.1 j := by
  simp_rw [compiled_catalog_return q f.1 (hPreserve f.1 f.2)]
  exact compiled_exterior_future_iff cap q M hPreserve (f.1 h) (f.1 j)

/-- This predicate records concrete physical readouts, not assumptions used
to populate a classifier. Its constructor below derives every field from the
compiled word and the independently specified current-preserving monoid. -/
def CompiledRealizes (q : K → S) (M : TransformationMonoid K) : Prop :=
  (∀ f : AdmittedAction M,∀ h,compiledOpenControl f.1
    (retainedPhysical sectorEmissionOrder (sectorSchedule q) (sectorInitial (S:=S) h) (Fintype.card S))=
    retainedPhysical sectorEmissionOrder (sectorSchedule q) (sectorInitial (S:=S) (f.1 h)) (Fintype.card S)) ∧
  (∀ f : AdmittedAction M,∀ ρ : Density (Basis (K ⊕ S)),
    radiationOfPhysical sectorEmissionOrder (Fintype.card S) (compiledOpenControl f.1 ρ)=
      radiationOfPhysical sectorEmissionOrder (Fintype.card S) ρ) ∧
  (∀ cap h j,CompiledExteriorFutureEq cap q M h j ↔ h=j)

theorem compiled_realizes (q : K → S) (M : TransformationMonoid K)
    (hPreserve : FiberPreservingMonoid q M) : CompiledRealizes q M :=
  ⟨fun f h => compiled_original_source_return q f.1 (hPreserve f.1 f.2) h,
    fun f ρ => compiled_complete_old_radiation f.1 ρ,
    fun cap h j => compiled_exterior_future_iff cap q M hPreserve h j⟩

/-- All five concrete classifier endpoints act on actual compiled native
sources and actual future exterior laws. Every comparison is surjective and
every source carrier has four histories; all five need not share one cut. -/
theorem compiled_all_five_interfaces :
    (Function.Surjective (id : X → X) ∧
      CompiledRealizes (id : X → X) (TransformationMonoid.identityOnly X) ∧
      derivedMemoryClass (id : X → X) (TransformationMonoid.identityOnly X) (identity_preserves id)=.flat) ∧
    (Function.Surjective unevenSector ∧
      CompiledRealizes unevenSector (TransformationMonoid.identityOnly X) ∧
      derivedMemoryClass unevenSector (TransformationMonoid.identityOnly X) (identity_preserves unevenSector)=.inert) ∧
    (Function.Surjective unevenSector ∧ CompiledRealizes unevenSector resetMonoid ∧
      derivedMemoryClass unevenSector resetMonoid reset_preserves=.aperiodicActive) ∧
    (Function.Surjective unevenSector ∧ CompiledRealizes unevenSector transientMonoid ∧
      derivedMemoryClass unevenSector transientMonoid transient_preserves=.transientlyGroupBearing) ∧
    (Function.Surjective unevenSector ∧ CompiledRealizes unevenSector reversibleMonoid ∧
      derivedMemoryClass unevenSector reversibleMonoid reversible_preserves=.kernelCoherent) := by
  exact ⟨⟨Function.surjective_id,compiled_realizes _ _ (identity_preserves id),flat_type⟩,
    ⟨uneven_surjective,compiled_realizes _ _ (identity_preserves unevenSector),inert_type⟩,
    ⟨uneven_surjective,compiled_realizes _ _ reset_preserves,aperiodic_type⟩,
    ⟨uneven_surjective,compiled_realizes _ _ transient_preserves,transient_type⟩,
    ⟨uneven_surjective,compiled_realizes _ _ reversible_preserves,kernel_type⟩⟩

theorem compiled_reset_all_exterior_futures (cap : ℕ) :
    ∀ g : AdmittedAction transientMonoid,CodeLawEq cap 2
      (compiledTerminalOutput unevenSector g.1 (compiledOpenControl tripletReset (catalog unevenSector (1 : X))))
      (compiledTerminalOutput unevenSector g.1 (compiledOpenControl tripletReset (catalog unevenSector (2 : X)))) := by
  apply (compiled_post_control_future_iff cap unevenSector transientMonoid transient_preserves
    ⟨tripletReset,Or.inr (Or.inr (Or.inl rfl))⟩ 1 2).mpr
  decide

/-- Actual primitive bill, before the separately declared remaining schedule.
The K fresh wires store the old input label and are then discarded. -/
theorem compiled_control_word_length (f : K → K) :
    (functionWord f).length=3*Fintype.card K := function_word_length f

/-- Original T4 return: ONE admitted control minimizes EVERY current-fiber
rank, acts by the actual compiled program on EVERY unknown source history,
and has exactly the retained exterior future distinctions of its image.
The source's existential minimizer is used; no generator-word-depth bound or
algorithm for recognizing an arbitrary semantic monoid is claimed. -/
theorem compiled_simultaneous_erasure (q : K → S) (M : TransformationMonoid K)
    (hPreserve : FiberPreservingMonoid q M) (hq : Function.Surjective q) :
    ∃ f : AdmittedAction M,
      (∀ s (g : AdmittedAction M),fiberRank q f.1 s≤fiberRank q g.1 s) ∧
      transformationRank f.1=∑ s : S,fiberRank q f.1 s ∧
      (∀ h,compiledOpenControl f.1
        (retainedPhysical sectorEmissionOrder (sectorSchedule q) (sectorInitial (S:=S) h) (Fintype.card S))=
        retainedPhysical sectorEmissionOrder (sectorSchedule q) (sectorInitial (S:=S) (f.1 h)) (Fintype.card S)) ∧
      (functionWord f.1).length=3*Fintype.card K ∧
      ∀ cap h j,(∀ g : AdmittedAction M,CodeLawEq cap 2
        (compiledTerminalOutput q g.1 (compiledOpenControl f.1 (catalog q h)))
        (compiledTerminalOutput q g.1 (compiledOpenControl f.1 (catalog q j)))) ↔ f.1 h=f.1 j := by
  let E := catalogSimultaneousErasure q M hPreserve hq
  refine ⟨E.simultaneous,?_,E.global_rank_sum E.simultaneous,?_,function_word_length _,?_⟩
  · intro s g
    rw [E.coordinate_minimum s]
    exact E.minimum_le s g
  · exact fun h => compiled_original_source_return q E.simultaneous.1
      (hPreserve E.simultaneous.1 E.simultaneous.2) h
  · exact fun cap h j => compiled_post_control_future_iff cap q M hPreserve E.simultaneous h j

end SixBirdsBH.SoftHair.MemoryCompiled
