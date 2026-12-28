import SixBirdsBH.Decoding.AncillasOutputs
import SixBirdsBH.Instruments.ReferenceProjective
import SixBirdsBH.Access.MonogamyMarginals
import SixBirdsBH.Access.NativeBellPartner

/-! The actual named outgoing/interior pair of an original evaporation
source. Extraction is a trace-family channel after a WIRE chart, not a basis
unitary that creates entanglement. The Bell-test threshold and its deficit
are independent of the generic monogamy inequality. No pair is silently
installed at clocks with empty radiation or empty Hole. Physical horizon
and infalling-apparatus recognition remain the separate smoothness adapter. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.Translation.Smoothness

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
attribute [local instance] Classical.propDecidable

variable {P E : Type} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] {order : P ≃ Fin n}

/-- The pair's physical labels are distinct by their actual clock ranks. -/
theorem labels_ne (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val) :
    r.val≠h.val := by
  intro he
  have hr := r.property
  have hh := h.property
  rw [he] at hr
  omega

/-- Initial radiation and terminal Hole are explicitly empty. In particular,
no endpoint is assigned an arbitrary default pair/fidelity. -/
theorem pair_availability (t : Fin (n+1)) :
    ((Nonempty (Radiation order t.val) ∧ Nonempty (Hole order t.val)) ↔
      0<t.val ∧ t.val<n) ∧ IsEmpty (Radiation order 0) ∧ IsEmpty (Hole order n) := by
  refine ⟨?_,⟨fun r => by have := r.property; omega⟩,⟨fun h => by
    have := h.property; have := (order h.val).isLt; omega⟩⟩
  constructor
  · rintro ⟨⟨r⟩,⟨h⟩⟩
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) r.property,
      lt_of_le_of_lt h.property (order h.val).isLt⟩
  · rintro ⟨hp,ht⟩
    refine ⟨⟨⟨order.symm ⟨0,by omega⟩,?_⟩⟩,⟨⟨order.symm ⟨t.val,ht⟩,?_⟩⟩⟩
    · simpa using hp
    · simp

def pairSet (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val) : Finset P :=
  {r.val,h.val}

/-- False names the declared outgoing wire; true names the declared interior
wire. There is no state-dependent chart or basis rotation. -/
def selectedPairEquiv (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val) :
    Selected (pairSet t r h) ≃ Bool where
  toFun q := decide (q.val=h.val)
  invFun b := if b then ⟨h.val,by simp [pairSet]⟩ else ⟨r.val,by simp [pairSet]⟩
  left_inv q := by
    apply Subtype.ext
    have hq : q.val=r.val ∨ q.val=h.val := by
      simpa only [pairSet,Finset.mem_insert,Finset.mem_singleton] using q.property
    rcases hq with hr | hh
    · simp [hr,labels_ne t r h]
    · simp [hh]
  right_inv b := by cases b <;> simp [labels_ne t r h]

def pairBasis (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val) :
    Basis (Selected (pairSet t r h)) ≃ (Qubit × Qubit) :=
  (wireBasisEquiv (selectedPairEquiv t r h)).trans twoBasisEquiv

theorem pair_coordinates (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val)
    (b : Basis (Selected (pairSet t r h))) :
    (pairBasis t r h b).1=b ⟨r.val,by simp [pairSet]⟩ ∧
      (pairBasis t r h b).2=b ⟨h.val,by simp [pairSet]⟩ := ⟨rfl,rfl⟩

def pairChart (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val) :
    Basis P ≃ ((Qubit × Qubit) × Basis (Unselected (pairSet t r h))) :=
  (outputChart (pairSet t r h)).trans (Equiv.prodCongr (pairBasis t r h) (Equiv.refl _))

/-- Genuine CPTP extraction: trace exactly the complement of the two named
physical wires; the only retained-coordinate change is pairBasis above. -/
def pairSelector (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val) :=
  traceFamily (pairChart t r h)

theorem selector_reference {R : Type} [Fintype R] [DecidableEq R]
    (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val)
    (rho : Density (R × Basis P)) :
    ((pairSelector t r h).withReference R).apply rho =
      (rho.reindex (referenceTraceChart R (pairChart t r h))).marginalRight :=
  traceFamily_reference _ _

/-- Full arbitrary inaccessible Ref/E_F, retained on the actual original
evolved source rather than inferred from its physical marginal. -/
def retainedPair (S : LegalSchedule order) (rho : Density (Basis P × Basis E))
    (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val) :=
  ((pairSelector t r h).withReference (Basis E)).apply
    ((S.state rho t.val).reindex (Equiv.prodComm _ _))

def pairState (S : LegalSchedule order) (rho : Density (Basis P × Basis E))
    (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val) :
    Density (Qubit × Qubit) :=
  (((S.state rho t.val).marginalRight).reindex (pairChart t r h)).marginalRight

theorem retained_pair_entry (S : LegalSchedule order) (rho : Density (Basis P × Basis E))
    (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val)
    (e f : Basis E) (a b : Qubit × Qubit) :
    (retainedPair S rho t r h).matrix (e,a) (f,b) =
      ∑ z : Basis (Unselected (pairSet t r h)),
        (S.state rho t.val).matrix ((pairChart t r h).symm (a,z),e)
          ((pairChart t r h).symm (b,z),f) := by
  rw [retainedPair,selector_reference]
  rfl

/-- The physical pair is the actual reference trace of the retained pair.
Every reference/off-diagonal block exists before this deliberate marginal. -/
theorem pair_state_from_retained (S : LegalSchedule order) (rho : Density (Basis P × Basis E))
    (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val) :
    ((retainedPair S rho t r h).reindex (Equiv.prodComm _ _)).marginalRight = pairState S rho t r h := by
  apply density_ext
  ext a b
  change (∑ e : Basis E,(retainedPair S rho t r h).matrix (e,a) (e,b)) =
    ∑ z : Basis (Unselected (pairSet t r h)),∑ e : Basis E,
      (S.state rho t.val).matrix ((pairChart t r h).symm (a,z),e)
        ((pairChart t r h).symm (b,z),e)
  simp_rw [retained_pair_entry]
  exact Finset.sum_comm

def fidelity (S : LegalSchedule order) (rho : Density (Basis P × Basis E))
    (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val) : ℝ :=
  bellOverlap (pairState S rho t r h)

/-- A normalized actual binary Bell test, with every external reference
untouched. This is a sampled probability, not an assumed smoothness law. -/
theorem actual_bell_probability (S : LegalSchedule order) (rho : Density (Basis P × Basis E))
    (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val) :
    ((luders binaryBellPOVM binary_bell_projective).withReference (Basis E)).probability true
      (retainedPair S rho t r h) = fidelity S rho t r h := by
  rw [reference_luders,luders_probability,reference_povm_probability]
  change outcomeProbability binaryBellPOVM true
    (((retainedPair S rho t r h).reindex (Equiv.prodComm _ _)).marginalRight) = _
  rw [pair_state_from_retained]
  unfold outcomeProbability fidelity bellOverlap
  rw [binary_bell_true_effect]

theorem fidelity_bounds (S : LegalSchedule order) (rho : Density (Basis P × Basis E))
    (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val) :
    0≤fidelity S rho t r h ∧ fidelity S rho t r h≤1 := by
  rw [← actual_bell_probability]
  exact ⟨Instrument.probability_nonnegative _ _ _,Instrument.probability_le_one _ _ _⟩

/-- Independently specified actual outgoing/partner correlation target. -/
def Threshold (S : LegalSchedule order) (rho : Density (Basis P × Basis E))
    (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val) (theta : ℝ) : Prop :=
  0≤theta ∧ theta≤1 ∧ 1-theta≤fidelity S rho t r h

def deficit (S : LegalSchedule order) (rho : Density (Basis P × Basis E))
    (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val) (theta : ℝ) : ℝ :=
  max 0 (1-theta-fidelity S rho t r h)

theorem deficit_nonneg (S : LegalSchedule order) (rho : Density (Basis P × Basis E))
    (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val) (theta : ℝ) :
    0≤deficit S rho t r h theta := le_max_left _ _

/-- Exact component-(e) translation at this actual original clock/pair.
The tolerance bounds are explicit, and no monogamy bound supplies the target. -/
theorem deficit_zero_iff (S : LegalSchedule order) (rho : Density (Basis P × Basis E))
    (t : Fin (n+1)) (r : Radiation order t.val) (h : Hole order t.val)
    (theta : ℝ) (ht0 : 0≤theta) (ht1 : theta≤1) :
    deficit S rho t r h theta=0 ↔ Threshold S rho t r h theta := by
  constructor
  · intro hz
    have hle : 1-theta-fidelity S rho t r h≤0 := by
      have hh := le_max_right 0 (1-theta-fidelity S rho t r h)
      change 1-theta-fidelity S rho t r h≤deficit S rho t r h theta at hh
      rwa [hz] at hh
    exact ⟨ht0,ht1,by linarith⟩
  · rintro ⟨_,_,hf⟩
    exact max_eq_left (by linarith)

/-- The original source fixture has B outgoing and A still interior at2. -/
def fixtureOutgoing : Radiation bellPartnerOrder 2 := ⟨phaseB,by decide⟩
def fixtureInterior : Hole bellPartnerOrder 2 := ⟨phaseA,by decide⟩

private theorem fixture_outside_C
    (p : Unselected (pairSet (⟨2,by decide⟩ : Fin 4) fixtureOutgoing fixtureInterior)) :
    p.val=phaseC := by
  rcases p with ⟨p,hp⟩
  rcases p with u | (f | b)
  · cases u
    exact False.elim (hp (by decide))
  · exact Fin.elim0 f
  · cases b
    · exact False.elim (hp (by decide))
    · rfl

private def fixtureOutside :
    Unselected (pairSet (⟨2,by decide⟩ : Fin 4) fixtureOutgoing fixtureInterior) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨phaseC,by decide⟩
  left_inv p := by apply Subtype.ext;exact (fixture_outside_C p).symm
  right_inv u := by cases u;rfl

private def fixtureRestBasis :
    Basis (Unselected (pairSet (⟨2,by decide⟩ : Fin 4) fixtureOutgoing fixtureInterior)) ≃ Qubit :=
  (wireBasisEquiv fixtureOutside).trans unitBasisEquiv

private theorem fixture_chart (a : Qubit × Qubit)
    (z : Basis (Unselected (pairSet (⟨2,by decide⟩ : Fin 4) fixtureOutgoing fixtureInterior))) :
    phasePhysicalChart ((pairChart (⟨2,by decide⟩ : Fin 4) fixtureOutgoing fixtureInterior).symm (a,z)) =
      (a.2,(a.1,z ⟨phaseC,by decide⟩)) := by
  rfl

/-- Actual original legal source, actual preterminal clock and named pair.
The outgoing/interior Bell overlap is1/4, while the Bell-entangled physical
partner lies in early radiation. No monogamy bound is substituted for it. -/
theorem native_fixture (theta : ℝ) :
    fidelity bellPartnerSchedule (phaseInitial false) (⟨2,by decide⟩ : Fin 4)
      fixtureOutgoing fixtureInterior=1/4 ∧
    deficit bellPartnerSchedule (phaseInitial false) (⟨2,by decide⟩ : Fin 4)
      fixtureOutgoing fixtureInterior theta=max 0 (3/4-theta) := by
  have hs : (bellPartnerSchedule.state (phaseInitial false) 2).marginalRight =
      bellPartnerPrepared.reindex phasePhysicalChart.symm := by
    have he := congrArg (Density.reindex phasePhysicalChart.symm)
      (bell_partner_original_source 2 (by decide))
    simpa only [density_reindex_symm] using he
  have hm (a b : Qubit × Qubit) :
      (pairState bellPartnerSchedule (phaseInitial false) (⟨2,by decide⟩ : Fin 4)
        fixtureOutgoing fixtureInterior).matrix a b =
      ∑ c : Qubit,bellPartnerPrepared.matrix (a.2,(a.1,c)) (b.2,(b.1,c)) := by
    unfold pairState
    rw [hs,density_reindex_trans]
    change (∑ z : Basis (Unselected
      (pairSet (⟨2,by decide⟩ : Fin 4) fixtureOutgoing fixtureInterior)),
      bellPartnerPrepared.matrix
        (phasePhysicalChart ((pairChart (⟨2,by decide⟩ : Fin 4) fixtureOutgoing fixtureInterior).symm (a,z)))
        (phasePhysicalChart ((pairChart (⟨2,by decide⟩ : Fin 4) fixtureOutgoing fixtureInterior).symm (b,z)))) = _
    simp_rw [fixture_chart]
    exact Fintype.sum_equiv fixtureRestBasis _ _ (fun _ => rfl)
  have hf : fidelity bellPartnerSchedule (phaseInitial false) (⟨2,by decide⟩ : Fin 4)
      fixtureOutgoing fixtureInterior=1/4 := by
    unfold fidelity bellOverlap
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type]
    simp_rw [hm,bell_partner_prepared_return]
    norm_num [Density.tensor,Matrix.kronecker_apply,basisState,Density.pure,Matrix.vecMulVec,
      bell_density_entry,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]
  refine ⟨hf,?_⟩
  unfold deficit
  rw [hf]
  congr 1
  ring

#print axioms labels_ne
#print axioms pair_availability
#print axioms pairSet
#print axioms selectedPairEquiv
#print axioms pairBasis
#print axioms pair_coordinates
#print axioms pairChart
#print axioms pairSelector
#print axioms selector_reference
#print axioms retainedPair
#print axioms pairState
#print axioms retained_pair_entry
#print axioms pair_state_from_retained
#print axioms fidelity
#print axioms actual_bell_probability
#print axioms fidelity_bounds
#print axioms Threshold
#print axioms deficit
#print axioms deficit_nonneg
#print axioms deficit_zero_iff
#print axioms fixtureOutgoing
#print axioms fixtureInterior
#print axioms native_fixture

end SixBirdsBH.Closure.Translation.Smoothness

