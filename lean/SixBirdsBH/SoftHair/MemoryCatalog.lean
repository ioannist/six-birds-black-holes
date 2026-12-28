import MemoryMonoid.Classification
import SixBirdsBH.SoftHair.FunctionChannel
import SixBirdsBH.Horizon.Quotients
/-! Fixed-cut OPEN-interface catalog actions. Every admitted function has one
total source-independent channel realizer, whose new input record is traced.
The algebraic identity/composition laws below are laws ON THE CATALOG.
The future class observes retained output densities after admitted controls;
it excludes the discarded record and includes the empty control. This is not
the P30 closed-unitary schedule's continuation class. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.SoftHair.MemoryCatalog
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Horizon
open SixBirdsBH.SoftHair.FunctionChannel MemoryMonoid

variable {K S : Type*} [Fintype K] [DecidableEq K]
  [Fintype S] [DecidableEq S] [Nonempty S]

def catalog (q : K → S) (h : K) : Density (Basis (K ⊕ S)) :=
  basisState (preparedBit q h)

theorem catalog_injective (q : K → S) : Function.Injective (catalog q) := by
  intro h j he
  have hb := basisState_injective he
  by_contra hn
  have hh := congrFun hb (.inl h)
  simp [preparedBit,hn] at hh

theorem catalog_original_source (q : K → S) (h : K) :
    SixBirdsBH.Architecture.retainedPhysical sectorEmissionOrder
      (sectorSchedule q) (sectorInitial (S:=S) h) (Fintype.card S)=catalog q h :=
  sector_physical_return q h

/-- The complete current radiation is the existing original-source readout. -/
theorem catalog_current_return (q : K → S) (h : K) :
    (SixBirdsBH.Architecture.radiationOfPhysical sectorEmissionOrder (Fintype.card S)
      (catalog q h)).reindex (wireBasisEquiv sectorRadiationWire)=sectorCurrentRadiation q h := by
  rw [← catalog_original_source]
  exact (congrArg (fun ρ => ρ.reindex (wireBasisEquiv sectorRadiationWire))
    (SixBirdsBH.Architecture.retained_current_return sectorEmissionOrder (sectorSchedule q)
      (sectorInitial (S:=S) h) (Fintype.card S)))

/-- Physical closure of every independently declared q-preserving action. -/
theorem catalog_control_return (q : K → S) (f : K → K)
    (hf : FiberPreserving q f) (h : K) :
    nativeOpenControl f (catalog q h)=catalog q (f h) :=
  native_open_catalog_return q f hf h

theorem catalog_control_identity (q : K → S) (h : K) :
    nativeOpenControl (Transformation.identity : K → K) (catalog q h)=catalog q h :=
  catalog_control_return q _ (fiberPreserving_identity q) h

theorem catalog_control_composition (q : K → S) (f g : K → K)
    (hf : FiberPreserving q f) (hg : FiberPreserving q g) (h : K) :
    nativeOpenControl g (nativeOpenControl f (catalog q h))=
      nativeOpenControl (Transformation.comp g f) (catalog q h) := by
  rw [catalog_control_return q f hf,catalog_control_return q g hg,
    catalog_control_return q _ (FiberPreserving.comp hf hg)]
  rfl

theorem catalog_control_faithful (q : K → S) (f g : K → K)
    (hf : FiberPreserving q f) (hg : FiberPreserving q g)
    (he : ∀ h,nativeOpenControl f (catalog q h)=nativeOpenControl g (catalog q h)) : f=g := by
  funext h
  apply catalog_injective q
  simpa only [catalog_control_return q f hf,catalog_control_return q g hg] using he h

/-- All entries of the old radiation are preserved for arbitrary densities,
not just for a recognized diagonal catalog state. The cut does not advance. -/
theorem catalog_control_old_radiation (f : K → K) (ρ : Density (Basis (K ⊕ S))) :
    SixBirdsBH.Architecture.radiationOfPhysical sectorEmissionOrder (Fintype.card S)
      (nativeOpenControl f ρ)=
    SixBirdsBH.Architecture.radiationOfPhysical sectorEmissionOrder (Fintype.card S) ρ :=
  native_open_actual_old_radiation f ρ

/-- Current equivalence of the actual catalog, rather than a prescribed label quotient. -/
theorem catalog_current_iff (q : K → S) (h j : K) :
    SixBirdsBH.Architecture.radiationOfPhysical sectorEmissionOrder (Fintype.card S) (catalog q h)=
      SixBirdsBH.Architecture.radiationOfPhysical sectorEmissionOrder (Fintype.card S) (catalog q j)
        ↔ q h=q j := by
  constructor
  · intro he
    apply (sector_native_current_iff q h j).mp
    rw [← catalog_current_return q h,← catalog_current_return q j,he]
  · intro he
    apply density_reindex_injective (wireBasisEquiv sectorRadiationWire)
    rw [catalog_current_return,catalog_current_return]
    exact (sector_native_current_iff q h j).mpr he

/-- Every finite word of admitted controls has an admitted composite. Thus
quantification over this actual monoid includes every retained-output future.
Equality of these densities is full retained-state tomography; the fresh
discarded record is absent from this observation domain. -/
def RetainedFutureEq (q : K → S) (M : TransformationMonoid K) (h j : K) : Prop :=
  ∀ f : AdmittedAction M,nativeOpenControl f.1 (catalog q h)=nativeOpenControl f.1 (catalog q j)

theorem retained_future_iff (q : K → S) (M : TransformationMonoid K) (h j : K) :
    RetainedFutureEq q M h j ↔ h=j := by
  constructor
  · intro he
    apply catalog_injective q
    have hi := he ⟨Transformation.identity,M.identity_mem⟩
    simpa only [catalog_control_identity] using hi
  · rintro rfl
    intro f
    rfl

/-- The declared future class is stable after every admitted open control.
After a reset it retains exactly the distinction in f(h), not the old record. -/
theorem post_control_future_iff (q : K → S) (M : TransformationMonoid K)
    (hPreserve : FiberPreservingMonoid q M) (f : AdmittedAction M) (h j : K) :
    (∀ g : AdmittedAction M,
      nativeOpenControl g.1 (nativeOpenControl f.1 (catalog q h))=
      nativeOpenControl g.1 (nativeOpenControl f.1 (catalog q j))) ↔ f.1 h=f.1 j := by
  simp_rw [catalog_control_return q f.1 (hPreserve f.1 f.2)]
  exact retained_future_iff q M (f.1 h) (f.1 j)

/-- Every retained-output test factors through this class; no access to the
discarded input record is smuggled into a later test. -/
theorem post_control_tests_equal {T : Type*} (q : K → S) (f : K → K)
    (hf : FiberPreserving q f) (h j : K) (he : f h=f j)
    (test : Density (Basis (K ⊕ S)) → T) :
    test (nativeOpenControl f (catalog q h))=test (nativeOpenControl f (catalog q j)) := by
  rw [catalog_control_return q f hf,catalog_control_return q f hf,he]

/-- Independently specified maximal effective control class at a fixed cut.
Its preservation/closure laws follow from equality of actual current data. -/
def qPreservingMonoid (q : K → S) : TransformationMonoid K where
  Mem := FiberPreserving q
  identity_mem := fiberPreserving_identity q
  comp_mem := FiberPreserving.comp

theorem q_preserving_monoid_preserves (q : K → S) :
    FiberPreservingMonoid q (qPreservingMonoid q) := fun _ h => h

/-- Canonical finite height/period and the ACTUAL ambient cyclic power group
for every admitted action. No recurrence certificate is supplied by callers. -/
noncomputable def catalogPowerGroup (M : TransformationMonoid K) (f : AdmittedAction M) :=
  ambientCyclicPowerGroupData f.2 (finiteHeightPeriodCertificate f.1)

/-- The minimizer is constructed inside the independently specified monoid.
Surjectivity is needed only to identify nonempty fibers and synchronization. -/
noncomputable def catalogSimultaneousErasure (q : K → S) (M : TransformationMonoid K)
    (hPreserve : FiberPreservingMonoid q M) (hq : Function.Surjective q) :
    FiberRankSimultaneousConclusion q M :=
  MM_T4_fiber_rank_vector_and_simultaneous_erasure q M hPreserve hq

noncomputable def catalogMinimumIdeal (M : TransformationMonoid K) :
    MinimumRankLocalGroupExistenceConclusion M :=
  MM_T5_minimum_rank_ideal_and_local_groups M

/-- Original T3's unique classifier, applied after the physical, current and
retained-future charts above identify the actual predictive carrier with K. -/
theorem catalog_unique_classification (q : K → S) (M : TransformationMonoid K)
    (hPreserve : FiberPreservingMonoid q M) :
    ∃! c,MemoryClassHolds (canonicalTaxonomy q M hPreserve (finiteMinimumRankData M)) c :=
  derivedMemoryClass_unique q M hPreserve

end SixBirdsBH.SoftHair.MemoryCatalog
