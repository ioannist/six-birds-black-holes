import SixBirdsBH.SoftHair.MemoryWitnesses
/-! Actual exterior-record readout after an open fixed-cut catalog control.
Every new input record is traced BEFORE the known remaining emission word.
Only the known schedule tail is unitary; the whole continuation class is open.
The future experiment class is the existing binary grade-two code family with
declared ancilla cap, evaluated on the actual terminal output density. -/
noncomputable section
namespace SixBirdsBH.SoftHair.MemoryReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Horizon SixBirdsBH.Architecture SixBirdsBH.Access
open SixBirdsBH.SoftHair.FunctionChannel SixBirdsBH.SoftHair.MemoryCatalog
open SixBirdsBH.SoftHair.MemoryWitnesses MemoryMonoid

variable {K S : Type*} [Fintype K] [DecidableEq K]
  [Fintype S] [DecidableEq S] [Nonempty S]

/-- One total control, trace of its fresh record, and the independently fixed
remaining physical word until every wire has been emitted. -/
def openTerminalOutput (q : K → S) (f : K → K) (ρ : Density (Basis (K ⊕ S))) :
    Density (Basis (K ⊕ S)) :=
  advancePhysical (sectorSchedule q) (Fintype.card S) (Fintype.card K) (nativeOpenControl f ρ)

/-- This is an equality of ACTUAL terminal quantum outputs. No run-time access
to f(h) or a new source preparation is used to implement the left side. -/
theorem open_terminal_original_return (q : K → S) (f : K → K)
    (hf : FiberPreserving q f) (h : K) :
    openTerminalOutput q f (catalog q h)=
      terminalPhysicalRadiation sectorEmissionOrder (sectorSchedule q) (sectorInitial (S:=S) (f h)) := by
  rw [terminal_from_retained (sectorSchedule q) _ (Fintype.card S) (by omega),
    sector_physical_return,Nat.add_sub_cancel_left]
  unfold openTerminalOutput
  rw [catalog_control_return q f hf]
  rfl

/-- The future class consists of actual exterior experimental laws AFTER
each admitted control. It contains the empty catalog control and excludes
the newly discarded input record. Arbitrary finite words are already in M. -/
def ExteriorRecordFutureEq (cap : ℕ) (q : K → S) (M : TransformationMonoid K) (h j : K) : Prop :=
  ∀ f : AdmittedAction M,CodeLawEq cap 2
    (openTerminalOutput q f (catalog q h)) (openTerminalOutput q f (catalog q j))

/-- Full retained-output equality is earned by existing tomography and
injectivity of the actual known remaining unitary, not assumed as the future
equivalence relation. The OPEN control itself may be rank dropping. -/
theorem exterior_future_chart (cap : ℕ) (q : K → S) (M : TransformationMonoid K) (h j : K) :
    ExteriorRecordFutureEq cap q M h j ↔ RetainedFutureEq q M h j := by
  constructor
  · intro he f
    exact (advance_physical_injective (sectorSchedule q) (Fintype.card S) (Fintype.card K))
      ((depth_two_code_laws_iff_density cap _ _).mp (he f))
  · intro he f
    apply (depth_two_code_laws_iff_density cap _ _).mpr
    exact congrArg (advancePhysical (sectorSchedule q) (Fintype.card S) (Fintype.card K)) (he f)

theorem exterior_future_iff (cap : ℕ) (q : K → S) (M : TransformationMonoid K) (h j : K) :
    ExteriorRecordFutureEq cap q M h j ↔ h=j := by
  rw [exterior_future_chart,retained_future_iff]

/-- Following f by every admitted control and then the known emission tail
can distinguish exactly f(h). A traced reset therefore coalesces all future
exterior experiment laws, even though keeping its record would distinguish. -/
theorem post_control_exterior_future_iff (cap : ℕ) (q : K → S) (M : TransformationMonoid K)
    (hPreserve : FiberPreservingMonoid q M) (f : AdmittedAction M) (h j : K) :
    (∀ g : AdmittedAction M,CodeLawEq cap 2
      (openTerminalOutput q g.1 (nativeOpenControl f.1 (catalog q h)))
      (openTerminalOutput q g.1 (nativeOpenControl f.1 (catalog q j)))) ↔ f.1 h=f.1 j := by
  simp_rw [catalog_control_return q f.1 (hPreserve f.1 f.2)]
  exact exterior_future_iff cap q M (f.1 h) (f.1 j)

/-- Full universal T6 panel, including actual subtype restrictions and the
proved fiberwise aperiodicity bridge, not merely its final decision label. -/
noncomputable def finiteInterfacePanel (q : K → S) (M : TransformationMonoid K)
    (hPreserve : FiberPreservingMonoid q M) :
    AperiodicityTaxonomyConclusion q M hPreserve (finiteMinimumRankData M)
      (canonicalTaxonomy q M hPreserve (finiteMinimumRankData M)) :=
  MM_T6_aperiodicity_and_five_class_interface_taxonomy q M hPreserve
    (finiteMinimumRankData M) (canonicalTaxonomy q M hPreserve (finiteMinimumRankData M))

theorem transient_actual_group_without_kernel_group :
    HasNontrivialLocalGroup transientMonoid ∧
      ¬HasKernelGroup (finiteMinimumRankData transientMonoid) := by
  refine ⟨(hasPeriodicElement_iff_hasNontrivialLocalGroup transientMonoid).mp transient_periodic,?_⟩
  intro h
  exact transient_no_minimum_periodic
    ((hasKernelGroup_iff_hasMinimumRankPeriodicElement _).mp h)

theorem reversible_actual_kernel_group :
    HasKernelGroup (finiteMinimumRankData reversibleMonoid) :=
  (hasKernelGroup_iff_hasMinimumRankPeriodicElement _).mpr reversible_minimum_periodic

theorem reset_canonical_height_period :
    (finiteHeightPeriodCertificate tripletReset).height=1 ∧
      (finiteHeightPeriodCertificate tripletReset).period=1 :=
  heightPeriodCertificate_unique _ resetCertificate

theorem swap_canonical_height_period :
    (finiteHeightPeriodCertificate tripletSwapA).height=0 ∧
      (finiteHeightPeriodCertificate tripletSwapA).period=2 :=
  heightPeriodCertificate_unique _ swapCertificate

theorem actual_reset_exterior_future_coalesces (cap : ℕ) :
    ∀ g : AdmittedAction transientMonoid,CodeLawEq cap 2
      (openTerminalOutput unevenSector g.1 (nativeOpenControl tripletReset (catalog unevenSector (1 : X))))
      (openTerminalOutput unevenSector g.1 (nativeOpenControl tripletReset (catalog unevenSector (2 : X)))) := by
  apply (post_control_exterior_future_iff cap unevenSector transientMonoid transient_preserves
    ⟨tripletReset,Or.inr (Or.inr (Or.inl rfl))⟩ 1 2).mpr
  decide

end SixBirdsBH.SoftHair.MemoryReturn
