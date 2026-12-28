import SixBirdsBH.SoftHair.MemoryCatalog
/-! Five concrete nonempty native-catalog interfaces. The current map and
admitted action class are declared independently of their classifier value.
All open realizers are provided uniformly by P38_MEMORY_CATALOG. The flat
interface has a different comparison map; none of the irreversible cases is
claimed to belong to the primary closed-unitary continuation category. -/
noncomputable section
namespace SixBirdsBH.SoftHair.MemoryWitnesses
open SixBirdsBH.Horizon SixBirdsBH.SoftHair.FunctionChannel
open SixBirdsBH.SoftHair.MemoryCatalog MemoryMonoid

abbrev X := Fin 4
def resetTwo : X → X := fun h => ![0,2,2,2] h

def resetMonoid : TransformationMonoid X where
  Mem L := L=Transformation.identity ∨ L=tripletReset
  identity_mem := Or.inl rfl
  comp_mem := by
    intro before after hb ha
    rcases hb with rfl | rfl <;> rcases ha with rfl | rfl <;> decide

def transientMonoid : TransformationMonoid X where
  Mem L := L=Transformation.identity ∨ L=tripletSwapA ∨ L=tripletReset ∨ L=resetTwo
  identity_mem := Or.inl rfl
  comp_mem := by
    intro before after hb ha
    rcases hb with rfl | rfl | rfl | rfl <;>
      rcases ha with rfl | rfl | rfl | rfl <;> decide

/-- All reversible sector-preserving catalog controls. On (1,3) fibers this
is the six-element S3 action, but the cardinality six is not needed below. -/
def reversibleMonoid : TransformationMonoid X where
  Mem L := FiberPreserving unevenSector L ∧ Function.Bijective L
  identity_mem := ⟨fiberPreserving_identity _,Function.bijective_id⟩
  comp_mem := by
    intro before after hb ha
    exact ⟨FiberPreserving.comp hb.1 ha.1,ha.2.comp hb.2⟩

theorem uneven_surjective : Function.Surjective unevenSector := by
  intro b
  cases b
  · exact ⟨0,by decide⟩
  · exact ⟨1,by decide⟩

theorem uneven_not_flat : ¬Flat unevenSector := by
  intro h
  have he := h (show unevenSector (1 : X)=unevenSector (2 : X) by decide)
  exact (by decide : (1 : X)≠2) he

theorem identity_preserves (q : X → S) :
    FiberPreservingMonoid q (TransformationMonoid.identityOnly X) := by
  intro L hL
  change L=Transformation.identity at hL
  subst L
  exact fiberPreserving_identity q

theorem reset_preserves : FiberPreservingMonoid unevenSector resetMonoid := by
  intro L hL
  rcases hL with rfl | rfl
  · exact fiberPreserving_identity _
  · exact triplet_reset_preserves

theorem resetTwo_preserves : FiberPreserving unevenSector resetTwo := by
  unfold FiberPreserving
  decide

theorem transient_preserves : FiberPreservingMonoid unevenSector transientMonoid := by
  intro L hL
  rcases hL with rfl | rfl | rfl | rfl
  · exact fiberPreserving_identity _
  · exact triplet_swapA_preserves
  · exact triplet_reset_preserves
  · exact resetTwo_preserves

theorem reversible_preserves : FiberPreservingMonoid unevenSector reversibleMonoid :=
  fun _ h => h.1

def resetCertificate : HeightPeriodCertificate tripletReset where
  height := 1
  period := 1
  period_pos := by decide
  image_stable := by unfold ImageStableAt ImageAt; decide
  recurrence := by unfold RecursAt; decide
  height_minimal := by
    intro k hk
    have he : k=0 := by omega
    subst k
    unfold ImageStableAt ImageAt
    decide
  period_minimal := by intro p hp hlt; omega

def resetTwoCertificate : HeightPeriodCertificate resetTwo where
  height := 1
  period := 1
  period_pos := by decide
  image_stable := by unfold ImageStableAt ImageAt; decide
  recurrence := by unfold RecursAt; decide
  height_minimal := by
    intro k hk
    have he : k=0 := by omega
    subst k
    unfold ImageStableAt ImageAt
    decide
  period_minimal := by intro p hp hlt; omega

def swapCertificate : HeightPeriodCertificate tripletSwapA where
  height := 0
  period := 2
  period_pos := by decide
  image_stable := by unfold ImageStableAt ImageAt; decide
  recurrence := by unfold RecursAt; decide
  height_minimal := by intro k hk; omega
  period_minimal := by
    intro p hp hlt
    have he : p=1 := by omega
    subst p
    decide

theorem identity_period_one (C : HeightPeriodCertificate (Transformation.identity : X → X)) :
    C.period=1 :=
  trivial_implies_aperiodic (TransformationMonoid.identityOnly X) (fun _ h => h) _ rfl C

theorem reset_aperiodic : Aperiodic resetMonoid := by
  intro L hL C
  rcases hL with rfl | rfl
  · exact identity_period_one C
  · exact (heightPeriodCertificate_unique C resetCertificate).2

theorem reset_not_trivial : ¬TransformationMonoid.Trivial resetMonoid := by
  intro h
  have he := congrFun (h tripletReset (Or.inr rfl)) (3 : X)
  exact (by decide : tripletReset (3 : X)≠Transformation.identity 3) he

theorem transient_periodic : HasPeriodicElement transientMonoid :=
  ⟨tripletSwapA,Or.inr (Or.inl rfl),swapCertificate,by decide⟩

theorem reversible_periodic : HasPeriodicElement reversibleMonoid :=
  ⟨tripletSwapA,⟨triplet_swapA_preserves,by decide⟩,swapCertificate,by decide⟩

def transientMinimum : MinimumRankData transientMonoid where
  minimum := 2
  witness := tripletReset
  witness_mem := Or.inr (Or.inr (Or.inl rfl))
  witness_rank := by decide
  minimum_le := by
    intro L hL
    rcases hL with rfl | rfl | rfl | rfl <;> decide

theorem transient_canonical_minimum : (finiteMinimumRankData transientMonoid).minimum=2 := by
  let D := finiteMinimumRankData transientMonoid
  have hle := D.minimum_le tripletReset (show transientMonoid.Mem tripletReset from
    Or.inr (Or.inr (Or.inl rfl)))
  have hge := transientMinimum.minimum_le D.witness D.witness_mem
  rw [D.witness_rank] at hge
  have hr : transformationRank tripletReset=2 := by decide
  rw [hr] at hle
  exact Nat.le_antisymm hle hge

theorem transient_no_minimum_periodic :
    ¬HasMinimumRankPeriodicElement (finiteMinimumRankData transientMonoid) := by
  rintro ⟨L,⟨hL,hRank⟩,C,hPeriod⟩
  rw [transient_canonical_minimum] at hRank
  rcases hL with rfl | rfl | rfl | rfl
  · have hr : transformationRank (Transformation.identity : X → X)=4 := by decide
    omega
  · have hr : transformationRank tripletSwapA=4 := by decide
    omega
  · have hp := (heightPeriodCertificate_unique C resetCertificate).2
    change C.period=1 at hp
    omega
  · have hp := (heightPeriodCertificate_unique C resetTwoCertificate).2
    change C.period=1 at hp
    omega

theorem reversible_rank (L : X → X) (hL : reversibleMonoid.Mem L) :
    transformationRank L=4 := by
  unfold transformationRank
  rw [Finset.card_image_of_injective _ hL.2.1]
  decide

theorem reversible_canonical_minimum : (finiteMinimumRankData reversibleMonoid).minimum=4 := by
  let D := finiteMinimumRankData reversibleMonoid
  exact D.witness_rank.symm.trans (reversible_rank D.witness D.witness_mem)

theorem reversible_minimum_periodic :
    HasMinimumRankPeriodicElement (finiteMinimumRankData reversibleMonoid) := by
  refine ⟨tripletSwapA,⟨⟨triplet_swapA_preserves,by decide⟩,?_⟩,swapCertificate,by decide⟩
  rw [reversible_canonical_minimum]
  decide

theorem flat_type :
    derivedMemoryClass (id : X → X) (TransformationMonoid.identityOnly X) (identity_preserves id)=
      .flat := by
  apply (memoryClassHolds_eq_classified
    (canonicalTaxonomy id _ (identity_preserves id) (finiteMinimumRankData _))
    (c:=.flat) (show Flat (id : X → X) from Function.injective_id)).symm

theorem inert_type :
    derivedMemoryClass unevenSector (TransformationMonoid.identityOnly X) (identity_preserves unevenSector)=
      .inert := by
  exact (memoryClassHolds_eq_classified
    (canonicalTaxonomy unevenSector _ (identity_preserves unevenSector) (finiteMinimumRankData _))
    (c:=.inert) ⟨uneven_not_flat,fun _ h => h⟩).symm

theorem aperiodic_type : derivedMemoryClass unevenSector resetMonoid reset_preserves=.aperiodicActive := by
  exact (memoryClassHolds_eq_classified
    (canonicalTaxonomy unevenSector _ reset_preserves (finiteMinimumRankData _))
    (c:=.aperiodicActive) ⟨uneven_not_flat,reset_not_trivial,reset_aperiodic⟩).symm

theorem transient_type :
    derivedMemoryClass unevenSector transientMonoid transient_preserves=.transientlyGroupBearing := by
  have hn : ¬TransformationMonoid.Trivial transientMonoid := by
    intro h
    obtain ⟨L,hL,hne⟩ := hasPeriodicElement_implies_active transientMonoid transient_periodic
    exact hne (h L hL)
  have ha : ¬Aperiodic transientMonoid := by
    intro h
    exact (aperiodic_iff_not_hasPeriodicElement transientMonoid).mp h transient_periodic
  exact (memoryClassHolds_eq_classified
    (canonicalTaxonomy unevenSector _ transient_preserves (finiteMinimumRankData _))
    (c:=.transientlyGroupBearing)
    ⟨uneven_not_flat,hn,ha,transient_periodic,transient_no_minimum_periodic⟩).symm

theorem kernel_type :
    derivedMemoryClass unevenSector reversibleMonoid reversible_preserves=.kernelCoherent := by
  have hn : ¬TransformationMonoid.Trivial reversibleMonoid := by
    intro h
    obtain ⟨L,hL,hne⟩ := hasPeriodicElement_implies_active reversibleMonoid reversible_periodic
    exact hne (h L hL)
  have ha : ¬Aperiodic reversibleMonoid := by
    intro h
    exact (aperiodic_iff_not_hasPeriodicElement reversibleMonoid).mp h reversible_periodic
  exact (memoryClassHolds_eq_classified
    (canonicalTaxonomy unevenSector _ reversible_preserves (finiteMinimumRankData _))
    (c:=.kernelCoherent) ⟨uneven_not_flat,hn,ha,reversible_minimum_periodic⟩).symm

/-- All five types occur across explicitly declared nonempty interfaces.
No assertion puts all five on one comparison or on the closed-unitary schedule. -/
theorem all_five_types :
    derivedMemoryClass (id : X → X) (TransformationMonoid.identityOnly X) (identity_preserves id)=.flat ∧
    derivedMemoryClass unevenSector (TransformationMonoid.identityOnly X) (identity_preserves unevenSector)=.inert ∧
    derivedMemoryClass unevenSector resetMonoid reset_preserves=.aperiodicActive ∧
    derivedMemoryClass unevenSector transientMonoid transient_preserves=.transientlyGroupBearing ∧
    derivedMemoryClass unevenSector reversibleMonoid reversible_preserves=.kernelCoherent :=
  ⟨flat_type,inert_type,aperiodic_type,transient_type,kernel_type⟩

/-- Concrete ground-level return of the rank-dropping minimizer to the
ORIGINAL legally prepared source, through the explicitly open channel. -/
theorem actual_reset_source_return (h : X) :
    nativeOpenControl tripletReset
      (SixBirdsBH.Architecture.retainedPhysical sectorEmissionOrder (sectorSchedule unevenSector)
        (sectorInitial (S:=Bool) h) (Fintype.card Bool))=
    SixBirdsBH.Architecture.retainedPhysical sectorEmissionOrder (sectorSchedule unevenSector)
      (sectorInitial (S:=Bool) (tripletReset h)) (Fintype.card Bool) :=
  native_original_source_return unevenSector tripletReset triplet_reset_preserves h

/-- On the declared retained-output future class R erases 1 versus 2;
the previously emitted radiation is nevertheless the same original marginal. -/
theorem actual_reset_future_coalesces :
    ∀ g : AdmittedAction transientMonoid,
      nativeOpenControl g.1 (nativeOpenControl tripletReset (catalog unevenSector (1 : X)))=
      nativeOpenControl g.1 (nativeOpenControl tripletReset (catalog unevenSector (2 : X))) := by
  apply (post_control_future_iff unevenSector transientMonoid transient_preserves
    ⟨tripletReset,Or.inr (Or.inr (Or.inl rfl))⟩ 1 2).mpr
  decide

end SixBirdsBH.SoftHair.MemoryWitnesses
