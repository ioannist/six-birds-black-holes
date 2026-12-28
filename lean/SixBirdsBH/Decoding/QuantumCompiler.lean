import SixBirdsBH.Decoding.QuantumTerminal

noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Prediction
variable {W D : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

def quantumCodeFamily {a d : ℕ} (c : QuantumCode W D a d) :=
  (realizedProgram c.1.1.val c.1.2.1.val c.1.2.2.1).forget.comp
    (reindexFamily (wireBasisEquiv c.2))

theorem quantumCodeFamily_run {a d : ℕ} (c : QuantumCode W D a d)
    (ρ : Density (Basis D × Basis W)) :
    ((quantumCodeFamily c).withReference (Basis D)).apply ρ=quantumCodeRun c ρ := by
  exact ((realizedProgram c.1.1.val c.1.2.1.val c.1.2.2.1).forget.comp_reference_apply
    (reindexFamily (wireBasisEquiv c.2)) ρ).trans
      (reindexFamily_reference (wireBasisEquiv c.2)
        (((realizedProgram c.1.1.val c.1.2.1.val c.1.2.2.1).forget.withReference (Basis D)).apply ρ))

theorem quantum_family_uniform_return {I O K G : Type*}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Nonempty O]
    [Fintype K] [Fintype G] [Nonempty G]
    (M : KrausFamily I O K) (ρ : Density (O × I)) (rows : G → Density (O × I))
    (hρ : ρ.matrix=(Fintype.card G : ℂ)⁻¹ • ∑ g,(rows g).matrix)
    (hrows : ∀ g,(M.withReference O).apply (rows g)=bellDensity O) :
    (M.withReference O).apply ρ=bellDensity O := by
  apply density_ext
  change krausMap (M.withReference O).op ρ.matrix=_
  rw [hρ,krausMap_smul,krausMap_sum]
  have hh (g : G) : krausMap (M.withReference O).op (rows g).matrix=(bellDensity O).matrix :=
    congrArg Density.matrix (hrows g)
  simp_rw [hh]
  have hn : (Fintype.card G : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    inv_mul_cancel₀ hn,one_smul]

theorem quantum_code_uniform_return {a d : ℕ} {G : Type*} [Fintype G] [Nonempty G]
    (c : QuantumCode W D a d) (ρ : Density (Basis D × Basis W))
    (rows : G → Density (Basis D × Basis W))
    (hρ : ρ.matrix=(Fintype.card G : ℂ)⁻¹ • ∑ g,(rows g).matrix)
    (hrows : ∀ g,QuantumExactSuccess (rows g) c) : QuantumExactSuccess ρ c := by
  classical
  have h := quantum_family_uniform_return (quantumCodeFamily c) ρ rows hρ
    (fun g => (quantumCodeFamily_run c (rows g)).trans (hrows g))
  exact (quantumCodeFamily_run c ρ).symm.trans h

variable {F Z : Type*} [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem terminal_quantum_depth (S : LegalSchedule order) :
    multiDepth (terminalQuantumProgram S)=(S.compiled n).length := by
  simp [terminalQuantumProgram,multiDepth,gateInstructions,terminalInverseWord,placedInverseWord]

def terminalQuantumCode (S : LegalSchedule order) :
    QuantumCode (ClassicalWires D F Z) D 0 (S.compiled n).length :=
  ⟨⟨⟨0,by omega⟩,⟨terminalQuantumProgram S,
    (mem_multiBoundedWords _ _).mpr (le_of_eq (terminal_quantum_depth S))⟩,
    diarySet,fun _ => ()⟩,diarySelection⟩

theorem terminal_quantum_code_uniform (S : LegalSchedule order) (f : F → Bool) :
    QuantumExactSuccess (terminalConditionedQuantum S f) (terminalQuantumCode S) :=
  terminal_quantum_diary_return S f

def terminalAccessEquiv (order : ClassicalWires D F Z ≃ Fin n) :
    Selected (accessSet (order:=order) (terminalClock n) ∅) ≃ ClassicalWires D F Z where
  toFun := Subtype.val
  invFun p := ⟨p,by simpa [accessSet,radiationSet,terminalClock] using (order p).isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual Ref/radiation marginal of the original formation purification.
The external E_F is traced only in constructing the declared accessible input. -/
def terminalPurifiedInput (S : LegalSchedule order) : Density (Basis D × Basis (ClassicalWires D F Z)) :=
  (referenceAccess (coherentScheduleState S (terminalClock n) ∅)).reindex
    (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (terminalAccessEquiv order)))

theorem conditioned_terminal_input_return (S : LegalSchedule order) (f : F → Bool) :
    (conditionedReferenceAccess S (terminalClock n) ∅ f).reindex
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (terminalAccessEquiv order)))=
        terminalConditionedQuantum S f := by
  have hAll (p : ClassicalWires D F Z) : p∈accessSet (order:=order) (terminalClock n) ∅ := by
    simpa [accessSet,radiationSet,terminalClock] using (order p).isLt
  letI : IsEmpty (Unselected (accessSet (order:=order) (terminalClock n) ∅)) :=
    ⟨fun p => p.property (hAll p.val)⟩
  unfold terminalConditionedQuantum
  rw [terminal_joint_return]
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  simp [conditionedReferenceAccess,Density.reindex,Density.marginalRight,partialTraceRight,
    Matrix.submatrix_apply,referenceAccessChart,wireBasisEquiv,terminalAccessEquiv,terminalClock,hAll,
    Fintype.sum_unique]
  calc
    _=∑ _ : Basis (Unselected (accessSet (order:=order) (terminalClock n) ∅)),
      (S.state (quantumScheduleInitial (D:=D) (Z:=Z) f) n).matrix (a,r) (b,s) := by
        apply Finset.sum_congr rfl
        intro x _
        apply congrArg₂ (fun p q => (S.state (quantumScheduleInitial (D:=D) (Z:=Z) f) n).matrix (p,r) (q,s))
        · funext w; exact dif_pos (hAll w)
        · funext w; exact dif_pos (hAll w)
    _=_ := by simp [Fintype.card_fun]

theorem terminal_purified_input_average (S : LegalSchedule order) :
    (terminalPurifiedInput S).matrix=(Fintype.card (F → Bool) : ℂ)⁻¹ •
      ∑ f,(terminalConditionedQuantum S f).matrix := by
  unfold terminalPurifiedInput
  ext a b
  change (referenceAccess (coherentScheduleState S (terminalClock n) ∅)).matrix _ _=_
  rw [coherent_referenceAccess_average]
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  have h := congrArg (fun ρ => ρ.matrix a b) (conditioned_terminal_input_return S f)
  exact congrArg ((Fintype.card (F → Bool) : ℂ)⁻¹ * ·) h

/-- The same concrete code returns the Bell target on the original purified
source's actual Ref/radiation marginal. No average-recovery premise is supplied. -/
theorem terminal_quantum_code_purified (S : LegalSchedule order) :
    QuantumExactSuccess (terminalPurifiedInput S) (terminalQuantumCode S) := by
  exact quantum_code_uniform_return (terminalQuantumCode S) (terminalPurifiedInput S)
    (terminalConditionedQuantum S) (terminal_purified_input_average S) (terminal_quantum_code_uniform S)

/-- Exact constructive costs for the gate-only coherent decoder. -/
theorem terminal_quantum_resources (S : LegalSchedule order) :
    multiDepth (terminalQuantumProgram S)=(S.compiled n).length ∧
    multiGateDepth (terminalQuantumProgram S)=(S.compiled n).length ∧
    multiGateCount (terminalQuantumProgram S)=(S.compiled n).length ∧
    multiMeasurementRounds (terminalQuantumProgram S)=0 ∧ multiTCount (terminalQuantumProgram S)=0 := by
  refine ⟨terminal_quantum_depth S,?_,?_,?_,?_⟩
  · rw [terminalQuantumProgram,gateInstructions_gateDepth]; simp [terminalInverseWord,placedInverseWord]
  · rw [terminalQuantumProgram,gateInstructions_gateCount]; simp [terminalInverseWord,placedInverseWord]
  · exact gateInstructions_measurementRounds _
  · rw [terminalQuantumProgram,gateInstructions_TCount]
    apply List.sum_eq_zero
    intro k hk
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hk
    exact terminalInverseWord_no_T S g hg

theorem terminal_quantum_TDepth (S : LegalSchedule order) : multiTDepth (terminalQuantumProgram S)=0 :=
  multiTDepth_zero_of_TCount_zero _ (terminal_quantum_resources S).2.2.2.2

theorem terminal_coherent_code_exists (S : LegalSchedule order) :
    ∃ c : QuantumCode (ClassicalWires D F Z) D 0 (S.compiled n).length,
      (∀ f : F → Bool,QuantumExactSuccess (terminalConditionedQuantum S f) c) ∧
        QuantumExactSuccess (terminalPurifiedInput S) c :=
  ⟨terminalQuantumCode S,terminal_quantum_code_uniform S,terminal_quantum_code_purified S⟩

end SixBirdsBH.Decoding
