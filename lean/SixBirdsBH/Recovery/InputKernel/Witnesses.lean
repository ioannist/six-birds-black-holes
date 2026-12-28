import SixBirdsBH.Recovery.InputKernel.Return

/-! Small exact witnesses for local certificate exports. No held-out model or
reserved control is instantiated. Positive witnesses check actual blank-only
axis transport; negative witnesses check one actual bad input. -/
noncomputable section
open scoped CharTwo
namespace SixBirdsBH.Recovery.InputKernel.Witnesses
open SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Recovery.InputKernel SixBirdsBH.Decoding.PartialCut
set_option maxHeartbeats 1800000
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

theorem binary_add_self_zero (v : BinaryLabel (ClassicalWires D F Z)) : v+v=0 := by
  apply Prod.ext <;> funext w <;> exact CharTwo.add_self_eq_zero _

/-- The correction has only original blank Z coordinates. A formation-Z
correction cannot be represented by this constructor. -/
def blankCorrection (c : Z → ZMod 2) : BinaryLabel (ClassicalWires D F Z) :=
  (0,fun w => match w with
    | .inl _ => 0
    | .inr (.inl _) => 0
    | .inr (.inr z) => c z)

theorem blankCorrection_mem (c : Z → ZMod 2) :
    blankCorrection (D:=D) (F:=F) c∈blankLabels := by
  exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem blankCorrection_of_mem (v : BinaryLabel (ClassicalWires D F Z))
    (hv : v∈blankLabels) : blankCorrection (fun z => v.2 (.inr (.inr z)))=v := by
  apply Prod.ext
  · funext w
    exact (hv.1 w).symm
  · funext w
    rcases w with d | (f | z)
    · exact (hv.2.1 d).symm
    · exact (hv.2.2 f).symm
    · rfl

/-- Finite wire checks only: no universal enumeration of input labels. -/
def axisSupportCheck (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (b : Bool) (d : D) (c : Z → ZMod 2) : Bool :=
  decide (∀ w : ClassicalWires D F Z,w∉A →
    (wordBinary word (diaryAxis b d+blankCorrection c)).1 w=0 ∧
    (wordBinary word (diaryAxis b d+blankCorrection c)).2 w=0)

theorem axis_cleanable_of_check (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (b : Bool) (d : D) (c : Z → ZMod 2)
    (hc : axisSupportCheck word A b d c=true) :
    diaryAxis (F:=F) (Z:=Z) b d∈inputAccess word A⊔blankLabels := by
  have hs := of_decide_eq_true hc
  apply Submodule.mem_sup.mpr
  refine ⟨diaryAxis b d+blankCorrection c,?_,blankCorrection c,blankCorrection_mem c,?_⟩
  · intro w hw
    exact hs w (Finset.mem_compl.mp hw)
  · rw [add_assoc,binary_add_self_zero,add_zero]

theorem check_of_axis_cleanable (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (b : Bool) (d : D)
    (hc : diaryAxis (F:=F) (Z:=Z) b d∈inputAccess word A⊔blankLabels) :
    ∃ c : Z → ZMod 2,axisSupportCheck word A b d c=true := by
  obtain ⟨a,ha,s,hs,has⟩ := Submodule.mem_sup.mp hc
  let c : Z → ZMod 2 := fun z => s.2 (.inr (.inr z))
  have he : blankCorrection (D:=D) (F:=F) c=s := blankCorrection_of_mem s hs
  refine ⟨c,?_⟩
  apply decide_eq_true
  have hc' : diaryAxis (F:=F) (Z:=Z) b d+blankCorrection c=a := by
    rw [he,← has,add_assoc,binary_add_self_zero,add_zero]
  intro w hw
  rw [hc']
  exact ha w (Finset.mem_compl.mpr hw)

theorem noBadC_of_checks (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (c : D → Z → ZMod 2)
    (hc : ∀ d,axisSupportCheck word A true d (c d)=true) : NoBadC word A := by
  intro v hv d
  have hclean := axis_cleanable_of_check word A true d (c d) (hc d)
  have hpair := (cleanable_iff_annihilates_complement labelPairing pairing_nondegenerate pairing_refl
    (inputAccess word A) (inputComplement word A) blankLabels (input_access_orthogonal word A)
    (diaryAxis true d)).mp hclean v hv
  simpa only [diaryAxis,if_true,pairing_z_right] using hpair

theorem noBadQ_of_checks (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (c : Bool → D → Z → ZMod 2)
    (hc : ∀ b d,axisSupportCheck word A b d (c b d)=true) : NoBadQ word A := by
  intro v hv d
  have hz := axis_cleanable_of_check word A true d (c true d) (hc true d)
  have hx := axis_cleanable_of_check word A false d (c false d) (hc false d)
  have hz' := (cleanable_iff_annihilates_complement labelPairing pairing_nondegenerate pairing_refl
    (inputAccess word A) (inputComplement word A) blankLabels (input_access_orthogonal word A)
    (diaryAxis true d)).mp hz v hv
  have hx' := (cleanable_iff_annihilates_complement labelPairing pairing_nondegenerate pairing_refl
    (inputAccess word A) (inputComplement word A) blankLabels (input_access_orthogonal word A)
    (diaryAxis false d)).mp hx v hv
  exact ⟨by simpa only [diaryAxis,if_true,pairing_z_right] using hz',
    by simpa [diaryAxis] using hx'⟩

theorem noBadC_iff_witnesses (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) :
    NoBadC word A ↔ ∀ d : D,∃c : Z → ZMod 2,axisSupportCheck word A true d c=true := by
  constructor
  · intro h d
    exact check_of_axis_cleanable word A true d (noBadC_axis_cleanable word A h d)
  · intro h
    classical
    choose c hc using h
    exact noBadC_of_checks word A c hc

theorem noBadQ_iff_witnesses (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) :
    NoBadQ word A ↔ ∀ b : Bool,∀ d : D,∃c : Z → ZMod 2,axisSupportCheck word A b d c=true := by
  constructor
  · intro h b d
    exact check_of_axis_cleanable word A b d (noBadQ_axis_cleanable word A h b d)
  · intro h
    classical
    choose c hc using h
    exact noBadQ_of_checks word A c hc

/-- A real bad input, checked on blanks, accessible outputs and a nonzero
diary coordinate. The flag true selects X; false selects Z. -/
def badInputCheck (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (b : Bool) (d : D)
    (v : BinaryLabel (ClassicalWires D F Z)) : Bool :=
  decide ((∀ z : Z,v.1 (.inr (.inr z))=0) ∧
    (∀ w∈A,(wordBinary word v).1 w=0 ∧ (wordBinary word v).2 w=0) ∧
    (if b then v.1 (.inl d)≠0 else v.2 (.inl d)≠0))

theorem not_noBadC_of_bad_input (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (d : D) (v : BinaryLabel (ClassicalWires D F Z))
    (hc : badInputCheck word A true d v=true) : ¬NoBadC word A := by
  have h := of_decide_eq_true hc
  intro hn
  have hk : v∈recoveryKernel word A := ⟨h.2.1,(blank_orthogonal_iff v).mpr h.1⟩
  exact h.2.2 (hn v hk d)

theorem not_noBadQ_of_bad_input (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (b : Bool) (d : D)
    (v : BinaryLabel (ClassicalWires D F Z)) (hc : badInputCheck word A b d v=true) :
    ¬NoBadQ word A := by
  have h := of_decide_eq_true hc
  intro hn
  have hk : v∈recoveryKernel word A := ⟨h.2.1,(blank_orthogonal_iff v).mpr h.1⟩
  have hd := hn v hk d
  cases b
  · exact h.2.2 hd.2
  · exact h.2.2 hd.1

variable {n : ℕ} {order : ClassicalWires D F Z≃Fin n}

theorem original_classical_of_checks (S : LegalSchedule order) (t : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (c : D → Z → ZMod 2)
    (hc : ∀d,axisSupportCheck (S.compiled t.val) (accessSet (order:=order) t J) true d (c d)=true) :
    ClassicalSuccess S t J := noBadC_classical_success S t J (noBadC_of_checks _ _ c hc)

theorem original_coherent_of_checks (S : LegalSchedule order) (t : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (c : Bool → D → Z → ZMod 2)
    (hc : ∀b d,axisSupportCheck (S.compiled t.val) (accessSet (order:=order) t J) b d (c b d)=true) :
    CoherentSuccess S t J := noBadQ_coherent_success S t J (noBadQ_of_checks _ _ c hc)

theorem public_one_diary_positive_check :
    axisSupportCheck ([] : List (CliffordGate (ClassicalWires (Fin 1) (Fin 0) (Fin 0))))
      Finset.univ true 0 (fun z => Fin.elim0 z)=true := by decide

theorem public_one_diary_negative_check :
    badInputCheck ([] : List (CliffordGate (ClassicalWires (Fin 1) (Fin 0) (Fin 0))))
      ∅ true 0 (xLabel (.inl 0))=true := by decide

end SixBirdsBH.Recovery.InputKernel.Witnesses
#print axioms SixBirdsBH.Recovery.InputKernel.Witnesses.binary_add_self_zero
#print axioms SixBirdsBH.Recovery.InputKernel.Witnesses.blankCorrection_mem
#print axioms SixBirdsBH.Recovery.InputKernel.Witnesses.blankCorrection_of_mem
#print axioms SixBirdsBH.Recovery.InputKernel.Witnesses.axis_cleanable_of_check
#print axioms SixBirdsBH.Recovery.InputKernel.Witnesses.check_of_axis_cleanable
#print axioms SixBirdsBH.Recovery.InputKernel.Witnesses.noBadC_of_checks
#print axioms SixBirdsBH.Recovery.InputKernel.Witnesses.noBadQ_of_checks
#print axioms SixBirdsBH.Recovery.InputKernel.Witnesses.noBadC_iff_witnesses
#print axioms SixBirdsBH.Recovery.InputKernel.Witnesses.noBadQ_iff_witnesses
#print axioms SixBirdsBH.Recovery.InputKernel.Witnesses.not_noBadC_of_bad_input
#print axioms SixBirdsBH.Recovery.InputKernel.Witnesses.not_noBadQ_of_bad_input
#print axioms SixBirdsBH.Recovery.InputKernel.Witnesses.original_classical_of_checks
#print axioms SixBirdsBH.Recovery.InputKernel.Witnesses.original_coherent_of_checks
#print axioms SixBirdsBH.Recovery.InputKernel.Witnesses.public_one_diary_positive_check
#print axioms SixBirdsBH.Recovery.InputKernel.Witnesses.public_one_diary_negative_check
