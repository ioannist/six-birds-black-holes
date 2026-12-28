import SixBirdsBH.Limits.NativeAlgebraicLoci
import SixBirdsBH.Limits.NativeDecouplingOverlap
import SixBirdsBH.Recovery.CoherentFullAccess
import SixBirdsBH.Recovery.ChannelReindex

/-!
Finite original-native budget return. Full-access success is constructed
for arbitrary physical isometries. A concrete nonzero-polynomial event on
one retained native history then excludes every proper operational access
and makes every positive-clock radiation density-label lens descriptive.
No probability, asymptotic statement, or desired budget is a source field.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Limits.NativeBudgetReturn
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeAlgebraicLoci
open SixBirdsBH.Limits.NativeCutPolynomials SixBirdsBH.Limits.NativeCutProperness
open SixBirdsBH.Limits.NativeCoherentClassical SixBirdsBH.Limits.NativeDecouplingOverlap

section GenericChannel
variable {I O T : Type*} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype T] [DecidableEq T]

theorem traceFamily_apply (e : I ≃ (O × T)) (ρ : Density I) :
    (traceFamily e).apply ρ = (ρ.reindex e).marginalRight := by
  apply density_ext
  ext a b
  simp [KrausFamily.apply, krausMap, traceFamily, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Equiv.apply_eq_iff_eq_symm_apply, mul_ite, ite_mul,
    Density.marginalRight, Density.reindex, partialTraceRight]

theorem reindexFamily_apply (e : I ≃ O) (ρ : Density I) :
    (reindexFamily e).apply ρ = ρ.reindex e := by
  rw [reindexFamily, traceFamily_apply]
  apply density_ext
  ext a b
  simp [Density.marginalRight, Density.reindex, partialTraceRight, attachUnit]

theorem adjoint_isometry (U : CMatrix I I) (hU : IsEncoding U) : IsEncoding Uᴴ := by
  change Uᴴᴴ * Uᴴ = 1
  rw [Matrix.conjTranspose_conjTranspose]
  exact mul_eq_one_comm.mp hU

theorem density_encode_adjoint_cancel (ρ : Density I) (U : CMatrix I I)
    (hU : IsEncoding U) :
    (ρ.encode U hU).encode Uᴴ (adjoint_isometry U hU) = ρ := by
  apply density_ext
  change Uᴴ * (U * ρ.matrix * Uᴴ) * Uᴴᴴ = ρ.matrix
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    _ = (Uᴴ * U) * ρ.matrix * (Uᴴ * U) := by noncomm_ring
    _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]

end GenericChannel

section FullPhysical
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem full_physical_marginal (ρ : Density (Basis W)) :
    ((ρ.reindex (physicalSelectionChart (Finset.univ : Finset W))).marginalRight).reindex
      (wireBasisEquiv fullSelectedEquiv) = ρ := by
  classical
  letI : Unique (Basis (Unselected (Finset.univ : Finset W))) :=
    { default := zeroWord _
      uniq := fun b => funext (fun w => False.elim (w.property (Finset.mem_univ w.val))) }
  apply density_ext
  ext p q
  change (∑ z : Basis (Unselected (Finset.univ : Finset W)),
    ρ.matrix ((physicalSelectionChart Finset.univ).symm
      ((wireBasisEquiv fullSelectedEquiv).symm p,z))
      ((physicalSelectionChart Finset.univ).symm
        ((wireBasisEquiv fullSelectedEquiv).symm q,z))) = ρ.matrix p q
  simp only [Fintype.sum_unique]
  congr 2 <;> funext w <;>
    simp [physicalSelectionChart, wireBasisEquiv, fullSelectedEquiv]

end FullPhysical

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

theorem full_classical_cut_reindex
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (d : D → Bool) (f : F → Bool) :
    (classicalCut U hU Finset.univ d f).reindex (wireBasisEquiv fullSelectedEquiv) =
      (classicalConditioned (Z:=Z) d f).encode U hU :=
  full_physical_marginal ((classicalConditioned (Z:=Z) d f).encode U hU)

/-- Full-access decoder: undo the actual physical U and trace its restored
formation/spectator output. This is one complete channel for the whole catalog. -/
def fullClassicalDecoder
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U) :=
  ((reindexFamily (wireBasisEquiv (fullSelectedEquiv (P:=ClassicalWires D F Z)))).comp
    (isometryFamily Uᴴ (adjoint_isometry U hU))).comp
      (traceFamily (sumBasisEquiv D (F ⊕ Z)))

theorem fullClassicalDecoder_returns
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (d : D → Bool) (f : F → Bool) :
    (fullClassicalDecoder U hU).apply (classicalCut U hU Finset.univ d f) =
      basisState (flagWord d) := by
  rw [fullClassicalDecoder, KrausFamily.comp_apply, KrausFamily.comp_apply,
    reindexFamily_apply, full_classical_cut_reindex, isometryFamily_apply,
    density_encode_adjoint_cancel, traceFamily_apply, classical_seed_factor,
    density_tensor_marginal]

/-- The physical inverse followed by the actual output-basis readout,
pulled back through the same complete decoder, proves classical success. -/
theorem classical_full_access
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U) :
    OperationalClassicalRecovery
      (fun l : (D → Bool) × (F → Bool) => classicalCut U hU Finset.univ l.1 l.2) Prod.fst := by
  refine ⟨pullbackPOVM (fullClassicalDecoder U hU) (flagReadoutPOVM D), ?_⟩
  intro l d
  rw [pullback_probability, fullClassicalDecoder_returns, flagReadout_basis_probability]

/-- Ref jointly with E_F remains maximally mixed under arbitrary physical U. -/
theorem reference_environment_preserved
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U) :
    ((physicalEvolution U hU (coherentInitial (D:=D) (F:=F) (Z:=Z))).reindex
      referenceEnvironmentChart).marginalRight = maximallyMixed (Basis D × Basis F) := by
  classical
  have he : (physicalEvolution U hU (coherentInitial (D:=D) (F:=F) (Z:=Z))).reindex
      referenceEnvironmentChart =
      interiorEvolution ((coherentInitial (D:=D) (F:=F) (Z:=Z)).reindex
        referenceEnvironmentChart) U hU := by
    unfold physicalEvolution
    rw [density_reindex_encode]
    apply density_ext
    change _ * _ * _ = _
    rw [referenceEnvironment_unitary]
    rfl
  rw [he, interiorEvolution_marginal]
  unfold coherentInitial
  rw [density_reindex_trans, density_reindex_trans, density_reindex_trans,
    coherent_reference_environment_diagram]
  exact quantumFormationPurified_reference

/-- Actual full-access coherent decoupling, including the inaccessible E_F.
No generic decoupling-to-decoder sufficiency or flatness is needed. -/
theorem coherent_full_access
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U) :
    Decoupled (coherentState U hU (Finset.univ : Finset (ClassicalWires D F Z))) := by
  classical
  let e := fullComplementBasis (P:=ClassicalWires D F Z) (E:=F)
  let σ := (maximallyMixed (Basis F)).reindex e.symm
  refine ⟨σ, ?_⟩
  apply density_reindex_injective (Equiv.prodCongr (Equiv.refl _) e)
  change (complementJoint ((physicalEvolution U hU
    (coherentInitial (D:=D) (F:=F) (Z:=Z))).reindex (coherentChart Finset.univ))).reindex
      (Equiv.prodCongr (Equiv.refl _) e) = _
  rw [coherent_full_complement_return, reference_environment_preserved,
    ← maximallyMixed_tensor]
  apply density_ext
  ext ⟨r,f⟩ ⟨s,g⟩
  simp [Density.reindex, Density.tensor, Matrix.kronecker_apply, σ]

section Schedule
variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin (n+1)}

/-- The inverse used by the full-access channel is exactly representable
by the already constructed native inverse word, with its actual gate bill. -/
theorem schedule_inverse_word_return (S : NativeSchedule order) (c : EvaporationClock (n+1)) :
    nativeListMatrix (nativeInverseWord (S.prefixWord c.val)) = (S.prefixMatrix c.val)ᴴ ∧
    nativeListMatrix (nativeInverseWord (S.prefixWord c.val)) * S.prefixMatrix c.val = 1 ∧
    (nativeInverseWord (S.prefixWord c.val)).length ≤ 7 * (S.prefixWord c.val).length := by
  exact ⟨native_inverse_matrix _, (S.prefix_inverse c.val).1, (S.prefix_inverse c.val).2.2⟩

abbrev Descriptive (S : NativeSchedule order) (c : EvaporationClock (n+1))
    (J : Finset (ClassicalWires D F Z)) :=
  DescriptiveRecovery (fun l : (D → Bool) × (F → Bool) =>
    classicalCut (S.prefixMatrix c.val) (S.prefix_isometry c.val)
      (accessSet (order:=order) c J) l.1 l.2) Prod.fst

abbrev Classical (S : NativeSchedule order) (c : EvaporationClock (n+1))
    (J : Finset (ClassicalWires D F Z)) :=
  OperationalClassicalRecovery (fun l : (D → Bool) × (F → Bool) =>
    classicalCut (S.prefixMatrix c.val) (S.prefix_isometry c.val)
      (accessSet (order:=order) c J) l.1 l.2) Prod.fst

abbrev Coherent (S : NativeSchedule order) (c : EvaporationClock (n+1))
    (J : Finset (ClassicalWires D F Z)) :=
  Decoupled (coherentState (S.prefixMatrix c.val) (S.prefix_isometry c.val)
    (accessSet (order:=order) c J))

theorem schedule_classical_full (S : NativeSchedule order) (c : EvaporationClock (n+1)) :
    Classical S c (interiorSet (order:=order) c) := by
  unfold Classical
  rw [full_accessSet]
  exact classical_full_access _ _

theorem schedule_descriptive_full (S : NativeSchedule order) (c : EvaporationClock (n+1)) :
    Descriptive S c (interiorSet (order:=order) c) :=
  operational_implies_descriptive _ _ (schedule_classical_full S c)

theorem schedule_coherent_full (S : NativeSchedule order) (c : EvaporationClock (n+1)) :
    Coherent S c (interiorSet (order:=order) c) := by
  unfold Coherent
  rw [full_accessSet]
  exact coherent_full_access _ _

theorem positive_access_nonempty (c : EvaporationClock (n+1)) (hc : 0 < c.val)
    (J : Finset (ClassicalWires D F Z)) : (accessSet (order:=order) c J).Nonempty := by
  let p := order.symm ⟨0, by omega⟩
  refine ⟨p, Finset.mem_union_left _ ?_⟩
  simp [radiationSet, p, hc]

theorem full_access_iff_legal (c : EvaporationClock (n+1))
    (J : Finset (ClassicalWires D F Z)) (hJ : LegalInterior (order:=order) c J) :
    accessSet (order:=order) c J = Finset.univ ↔ J = interiorSet (order:=order) c := by
  constructor
  · intro hfull
    have hcard := access_card (order:=order) c J hJ
    have hN : Fintype.card (ClassicalWires D F Z) = n+1 := by
      simpa using Fintype.card_congr order
    rw [hfull, Finset.card_univ, hN] at hcard
    apply Finset.eq_of_subset_of_card_le ((legal_interior_iff c J).mp hJ)
    rw [interiorSet_card]
    have ht := c.isLt
    omega
  · rintro rfl
    exact full_accessSet c

def DescriptiveAtBudget (S : NativeSchedule order) (c : EvaporationClock (n+1)) (b : ℕ) : Prop :=
  ∃ J, LegalInterior (order:=order) c J ∧ J.card=b ∧ Descriptive S c J

def ClassicalAtBudget (S : NativeSchedule order) (c : EvaporationClock (n+1)) (b : ℕ) : Prop :=
  ∃ J, LegalInterior (order:=order) c J ∧ J.card=b ∧ Classical S c J

def CoherentAtBudget (S : NativeSchedule order) (c : EvaporationClock (n+1)) (b : ℕ) : Prop :=
  ∃ J, LegalInterior (order:=order) c J ∧ J.card=b ∧ Coherent S c J

theorem descriptive_budget_exists (S : NativeSchedule order) (c : EvaporationClock (n+1)) :
    ∃ b, DescriptiveAtBudget S c b :=
  ⟨_, _, interiorSet_legal c, rfl, schedule_descriptive_full S c⟩

theorem classical_budget_exists (S : NativeSchedule order) (c : EvaporationClock (n+1)) :
    ∃ b, ClassicalAtBudget S c b :=
  ⟨_, _, interiorSet_legal c, rfl, schedule_classical_full S c⟩

theorem coherent_budget_exists (S : NativeSchedule order) (c : EvaporationClock (n+1)) :
    ∃ b, CoherentAtBudget S c b :=
  ⟨_, _, interiorSet_legal c, rfl, schedule_coherent_full S c⟩

def descriptiveBudget (S : NativeSchedule order) (c : EvaporationClock (n+1)) : ℕ :=
  Nat.find (descriptive_budget_exists S c)

def classicalBudget (S : NativeSchedule order) (c : EvaporationClock (n+1)) : ℕ :=
  Nat.find (classical_budget_exists S c)

def coherentBudget (S : NativeSchedule order) (c : EvaporationClock (n+1)) : ℕ :=
  Nat.find (coherent_budget_exists S c)

variable [Nonempty D]

/-- Concrete algebraic event in the initial word variable of one retained
history. Only a single chosen cross-diary pair is needed for exclusions. -/
def GoodEvent {L : ℕ} {depth : Fin n → ℕ} (h : NativeHistory order L depth)
    (d0 d1 : D → Bool) (f0 : F → Bool) : Prop :=
  ∀ c : EvaporationClock (n+1), 0 < c.val →
    (∀ A : Finset (ClassicalWires D F Z), A ≠ Finset.univ →
      MvPolynomial.eval (coordinates (nativeWordMatrix h.1))
        (sourceOverlap order h.2 c.val A
          (flagWord (classicalFlags (Z:=Z) d0 f0))
          (flagWord (classicalFlags (Z:=Z) d1 f0))) ≠ 0) ∧
    (∀ A : Finset (ClassicalWires D F Z), A.Nonempty →
      ∀ (d e : D → Bool) (f g : F → Bool), d ≠ e →
        MvPolynomial.eval (coordinates (nativeWordMatrix h.1))
          (sourceCollision order h.2 c.val A
            (flagWord (classicalFlags (Z:=Z) d f))
            (flagWord (classicalFlags (Z:=Z) e g))) ≠ 0)

theorem good_descriptive {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (d0 d1 : D → Bool) (f0 : F → Bool)
    (hg : GoodEvent h d0 d1 f0) (c : EvaporationClock (n+1)) (hc : 0 < c.val)
    (J : Finset (ClassicalWires D F Z)) : Descriptive (nativeSampledSchedule order h) c J := by
  intro l k he
  by_contra hn
  apply (hg c hc).2 (accessSet (order:=order) c J) (positive_access_nonempty c hc J)
    l.1 k.1 l.2 k.2 hn
  exact (collision_actual_prefix_iff order h c.val hc _ _ _).mpr he

theorem good_classical_iff_full {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (d0 d1 : D → Bool) (f0 : F → Bool)
    (hne : d0 ≠ d1) (hg : GoodEvent h d0 d1 f0)
    (c : EvaporationClock (n+1)) (hc : 0 < c.val)
    (J : Finset (ClassicalWires D F Z)) (hJ : LegalInterior (order:=order) c J) :
    Classical (nativeSampledSchedule order h) c J ↔ J = interiorSet (order:=order) c := by
  constructor
  · intro hs
    apply (full_access_iff_legal c J hJ).mp
    by_contra hA
    apply (hg c hc).1 (accessSet (order:=order) c J) hA
    exact operational_actual_prefix_zero order h c.val hc _
      (fun l : (D → Bool) × (F → Bool) => flagWord (classicalFlags (Z:=Z) l.1 l.2))
      Prod.fst hs (d0,f0) (d1,f0) hne
  · rintro rfl
    exact schedule_classical_full _ _

theorem good_coherent_iff_full {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (d0 d1 : D → Bool) (f0 : F → Bool)
    (hne : d0 ≠ d1) (hg : GoodEvent h d0 d1 f0)
    (c : EvaporationClock (n+1)) (hc : 0 < c.val)
    (J : Finset (ClassicalWires D F Z)) (hJ : LegalInterior (order:=order) c J) :
    Coherent (nativeSampledSchedule order h) c J ↔ J = interiorSet (order:=order) c := by
  constructor
  · intro hs
    apply (full_access_iff_legal c J hJ).mp
    by_contra hA
    apply (hg c hc).1 (accessSet (order:=order) c J) hA
    rw [sourceOverlap_actual_prefix order h c.val hc]
    exact original_decoupled_overlap_zero _ _ _ hs d0 d1 f0 f0 hne
  · rintro rfl
    exact schedule_coherent_full _ _

theorem good_descriptiveBudget {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (d0 d1 : D → Bool) (f0 : F → Bool)
    (hg : GoodEvent h d0 d1 f0) (c : EvaporationClock (n+1)) (hc : 0 < c.val) :
    descriptiveBudget (nativeSampledSchedule order h) c = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min'
  exact ⟨∅, (by simp [LegalInterior]), rfl, good_descriptive h d0 d1 f0 hg c hc ∅⟩

theorem good_classicalBudget {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (d0 d1 : D → Bool) (f0 : F → Bool)
    (hne : d0 ≠ d1) (hg : GoodEvent h d0 d1 f0)
    (c : EvaporationClock (n+1)) (hc : 0 < c.val) :
    classicalBudget (nativeSampledSchedule order h) c = n+1-c.val := by
  obtain ⟨J,hJ,hcard,hs⟩ := Nat.find_spec
    (classical_budget_exists (nativeSampledSchedule order h) c)
  have he := (good_classical_iff_full h d0 d1 f0 hne hg c hc J hJ).mp hs
  rw [he, interiorSet_card] at hcard
  exact hcard.symm

theorem good_coherentBudget {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (d0 d1 : D → Bool) (f0 : F → Bool)
    (hne : d0 ≠ d1) (hg : GoodEvent h d0 d1 f0)
    (c : EvaporationClock (n+1)) (hc : 0 < c.val) :
    coherentBudget (nativeSampledSchedule order h) c = n+1-c.val := by
  obtain ⟨J,hJ,hcard,hs⟩ := Nat.find_spec
    (coherent_budget_exists (nativeSampledSchedule order h) c)
  have he := (good_coherent_iff_full h d0 d1 f0 hne hg c hc J hJ).mp hs
  rw [he, interiorSet_card] at hcard
  exact hcard.symm

/-- The finite positive-clock native profile, uniform over all catalogue
inputs and all legal choices of assisted interior subsets. -/
theorem good_positive_budget_profile {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (d0 d1 : D → Bool) (f0 : F → Bool)
    (hne : d0 ≠ d1) (hg : GoodEvent h d0 d1 f0)
    (c : EvaporationClock (n+1)) (hc : 0 < c.val) :
    descriptiveBudget (nativeSampledSchedule order h) c = 0 ∧
    classicalBudget (nativeSampledSchedule order h) c = n+1-c.val ∧
    coherentBudget (nativeSampledSchedule order h) c = n+1-c.val :=
  ⟨good_descriptiveBudget h d0 d1 f0 hg c hc,
    good_classicalBudget h d0 d1 f0 hne hg c hc,
    good_coherentBudget h d0 d1 f0 hne hg c hc⟩

end Schedule

#print axioms traceFamily_apply
#print axioms reindexFamily_apply
#print axioms adjoint_isometry
#print axioms density_encode_adjoint_cancel
#print axioms full_physical_marginal
#print axioms full_classical_cut_reindex
#print axioms fullClassicalDecoder
#print axioms fullClassicalDecoder_returns
#print axioms classical_full_access
#print axioms reference_environment_preserved
#print axioms coherent_full_access
#print axioms schedule_inverse_word_return
#print axioms Descriptive
#print axioms Classical
#print axioms Coherent
#print axioms schedule_classical_full
#print axioms schedule_descriptive_full
#print axioms schedule_coherent_full
#print axioms positive_access_nonempty
#print axioms full_access_iff_legal
#print axioms DescriptiveAtBudget
#print axioms ClassicalAtBudget
#print axioms CoherentAtBudget
#print axioms descriptive_budget_exists
#print axioms classical_budget_exists
#print axioms coherent_budget_exists
#print axioms descriptiveBudget
#print axioms classicalBudget
#print axioms coherentBudget
#print axioms GoodEvent
#print axioms good_descriptive
#print axioms good_classical_iff_full
#print axioms good_coherent_iff_full
#print axioms good_descriptiveBudget
#print axioms good_classicalBudget
#print axioms good_coherentBudget
#print axioms good_positive_budget_profile

end SixBirdsBH.Limits.NativeBudgetReturn
