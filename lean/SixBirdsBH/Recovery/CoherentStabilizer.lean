import SixBirdsBH.Recovery.StabilizerConverse
import SixBirdsBH.Recovery.CoherentSource
import SixBirdsBH.Evaporation.ScheduleWireBridge

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction

section ComplementRelabel
variable {R A C T : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype C] [DecidableEq C] [Fintype T] [DecidableEq T]

theorem referenceAccess_complement_reindex (ρ : Density (R × (A × C))) (e : C ≃ T) :
    referenceAccess (ρ.reindex (Equiv.prodCongr (Equiv.refl R) (Equiv.prodCongr (Equiv.refl A) e)))=
      referenceAccess ρ := by
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  change (∑ t,ρ.matrix (r,(a,e.symm t)) (s,(b,e.symm t)))=∑ c,ρ.matrix (r,(a,c)) (s,(b,c))
  exact e.symm.sum_comp (fun c => ρ.matrix (r,(a,c)) (s,(b,c)))

theorem complementJoint_complement_reindex (ρ : Density (R × (A × C))) (e : C ≃ T) :
    complementJoint (ρ.reindex (Equiv.prodCongr (Equiv.refl R) (Equiv.prodCongr (Equiv.refl A) e)))=
      (complementJoint ρ).reindex (Equiv.prodCongr (Equiv.refl R) e) := by
  apply density_ext
  rfl

variable [Nonempty R]

theorem Decoupled.complement_reindex {ρ : Density (R × (A × C))} (h : Decoupled ρ) (e : C ≃ T) :
    Decoupled (ρ.reindex (Equiv.prodCongr (Equiv.refl R) (Equiv.prodCongr (Equiv.refl A) e))) := by
  obtain ⟨σ,hσ⟩ := h
  refine ⟨σ.reindex e,?_⟩
  rw [complementJoint_complement_reindex,hσ]
  apply density_ext
  rfl

end ComplementRelabel

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z]

def coherentRCAWires (A : Finset (ClassicalWires D F Z)) :
    (ClassicalWires D F Z ⊕ (D ⊕ F)) ≃ ((D ⊕ (Unselected A ⊕ F)) ⊕ Selected A) where
  toFun
    | .inl p => if hp : p∈A then .inr ⟨p,hp⟩ else .inl (.inr (.inl ⟨p,hp⟩))
    | .inr (.inl d) => .inl (.inl d)
    | .inr (.inr f) => .inl (.inr (.inr f))
  invFun
    | .inl (.inl d) => .inr (.inl d)
    | .inl (.inr (.inl u)) => .inl u.val
    | .inl (.inr (.inr f)) => .inr (.inr f)
    | .inr a => .inl a.val
  left_inv p := by
    rcases p with p | d | f
    · by_cases hp : p∈A <;> simp [hp]
    · rfl
    · rfl
  right_inv p := by
    rcases p with d | a
    · rcases d with d | u | f
      · rfl
      · simp [u.property]
      · rfl
    · simp [a.property]

def coherentComplementSplit (A : Finset (ClassicalWires D F Z)) :=
  sumBasisEquiv (Unselected A) F

theorem coherent_rca_diagram (A : Finset (ClassicalWires D F Z)) :
    (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F)).symm.trans
      ((wireBasisEquiv (coherentRCAWires A)).trans
        (rcaBasisChart.trans (Equiv.prodCongr (Equiv.refl (Basis D))
          (Equiv.prodCongr (Equiv.refl (Basis (Selected A))) (coherentComplementSplit A)))))=
      coherentChart A := by
  apply Equiv.ext
  intro p
  rfl

/-- Transport a prepared density through the explicit chart while keeping
the source opaque, so the return does not unfold its preparation/evolution. -/
theorem coherent_prepared_rca_return (A : Finset (ClassicalWires D F Z))
    (ρ : Density (Basis (ClassicalWires D F Z) × Basis (D ⊕ F)))
    (hp : HasCliffordPreparation (ρ.reindex
      (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F)).symm)) :
    ∃ word : List (CliffordGate ((D ⊕ (Unselected A ⊕ F)) ⊕ Selected A)),
      (stabilizerTripartite word).reindex (Equiv.prodCongr (Equiv.refl (Basis D))
        (Equiv.prodCongr (Equiv.refl (Basis (Selected A))) (coherentComplementSplit A)))=
          ρ.reindex (coherentChart A) := by
  -- Fix structural wire instances before classical decision procedures are
  -- enabled for the density-chart rewrites; the preparation must use these
  -- same wire instances as stabilizerTripartite.
  letI : DecidableEq (Unselected A ⊕ F) := inferInstance
  letI : DecidableEq (Selected A) := inferInstance
  letI : DecidableEq ((D ⊕ (Unselected A ⊕ F)) ⊕ Selected A) := inferInstance
  obtain ⟨word,hw⟩ := hp.relabel (V:=((D ⊕ (Unselected A ⊕ F)) ⊕ Selected A)) (coherentRCAWires A)
  classical
  refine ⟨word,?_⟩
  unfold stabilizerTripartite
  rw [hw,density_reindex_trans,density_reindex_trans,density_reindex_trans,coherent_rca_diagram]

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- The actual complete physical/reference/environment state has a typed
Clifford preparation after the original legal evolution. -/
theorem coherent_state_wire_prepared (S : LegalSchedule order) (c : EvaporationClock n) :
    HasCliffordPreparation ((S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).reindex
      (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F)).symm) := by
  have he : ((coherentInitial (D:=D) (F:=F) (Z:=Z)).reindex
      (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F)).symm).encode
        (cliffordCircuitMatrix (S.extendedWord (D ⊕ F) c.val))
        (cliffordCircuit_isClifford _).1=
      (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).reindex
        (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F)).symm := by
    unfold LegalSchedule.state
    rw [density_reindex_encode]
    apply density_ext
    simp only [Density.encode]
    rw [S.extendedWord_matrix]
    rfl
  rw [← he]
  exact coherentInitial_prepared.evolve _

/-- Full original-source word return with physical Access separate from Ref
and the whole untouched complement, including E_F. -/
theorem coherent_schedule_stabilizer_word (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    ∃ word : List (CliffordGate ((D ⊕ (Unselected (accessSet (order:=order) c J) ⊕ F)) ⊕
      Selected (accessSet (order:=order) c J))),
      (stabilizerTripartite word).reindex (Equiv.prodCongr (Equiv.refl (Basis D))
        (Equiv.prodCongr (Equiv.refl (Basis (Selected (accessSet (order:=order) c J))))
          (coherentComplementSplit (accessSet (order:=order) c J))))=coherentScheduleState S c J := by
  classical
  exact coherent_prepared_rca_return (accessSet (order:=order) c J)
    (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val) (coherent_state_wire_prepared S c)

/-- The genuine primary Clifford source turns injectivity into operational
whole-complement decoupling; the decoder is returned by the existing theorem. -/
theorem primary_operator_injective_decoupled (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hinj : Function.Injective (encodedOperator (referenceAccess (coherentScheduleState S c J)))) :
    Decoupled (coherentScheduleState S c J) := by
  classical
  obtain ⟨word,hw⟩ := coherent_schedule_stabilizer_word S c J
  have ha : referenceAccess (stabilizerTripartite word)=referenceAccess (coherentScheduleState S c J) := by
    rw [← hw,referenceAccess_complement_reindex]
  have hi : Function.Injective (encodedOperator (referenceAccess (stabilizerTripartite word))) := by
    rwa [ha]
  have hd := (stabilizer_injective_decoupled word hi).complement_reindex
    (coherentComplementSplit (accessSet (order:=order) c J))
  rwa [hw] at hd

end SixBirdsBH.Recovery
