import SixBirdsBH.Decoding.AncillasOutputs
import SixBirdsBH.Recovery.InitialAccess

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Prediction
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

def gateInstructions (w : List (PlacedGate W)) : List (MultiInstruction W) :=
  w.map (fun g => .gates (singletonLayer g))

/-- A real final-outcome chart for a gate-only prefix and one last instrument. -/
def finalOutcome (w : List (PlacedGate W)) (a : MultiInstruction W) :
    MultiHistory (gateInstructions w++[a]) ≃ a.Outcome := by
  induction w with
  | nil => exact
      { toFun := Prod.fst,invFun := fun r => (r,PUnit.unit)
        left_inv := fun r => by cases r.2; rfl
        right_inv := fun _ => rfl }
  | cons g w ih => exact
      { toFun := fun h => ih h.2
        invFun := fun r => (PUnit.unit,ih.symm r)
        left_inv := fun h => by rcases h with ⟨r,h⟩; cases r; simp
        right_inv := fun r => by simp }

theorem final_program_word (w : List (PlacedGate W)) (a : MultiInstruction W)
    (h : MultiHistory (gateInstructions w++[a])) :
    programWord MultiInstruction.instrument (gateInstructions w++[a]) h=
      a.instrument.op (finalOutcome w a h) ()*placedWordMatrix w := by
  induction w with
  | nil => simp [gateInstructions,programWord,finalOutcome,placedWordMatrix]
  | cons g w ih =>
    change programWord MultiInstruction.instrument (gateInstructions w++[a]) h.2*
      gateLayerMatrix (singletonLayer g)=_
    rw [ih]
    simp only [gateLayerMatrix,singletonLayer_word,placedWordMatrix,Matrix.one_mul]
    exact Matrix.mul_assoc _ _ _

def allZRound (q : W) : PauliRound W := ⟨fun _ => some .z,⟨q,rfl⟩⟩
def allZInstruction (q : W) : MultiInstruction W := .measure (allZRound q)

theorem tensor_basis_projector (h : Basis W) :
    FiniteTensor.matrix (fun w => (basisState (h w)).matrix)=(basisState h).matrix := by
  ext a b
  by_cases ha : a=h
  · subst a
    by_cases hb : b=h
    · subst b; simp [FiniteTensor.matrix,basisState,Density.pure,Matrix.vecMulVec]
    · obtain ⟨q,hq⟩ : ∃ q,b q≠h q := Function.ne_iff.mp hb
      simp only [FiniteTensor.matrix,basisState,Density.pure,Matrix.vecMulVec]
      have hz : (∏ w,(if h w=h w then (1 : ℂ) else 0)*star (if b w=h w then (1 : ℂ) else 0))=0 :=
        Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])
      simpa [hb] using hz
  · obtain ⟨q,hq⟩ : ∃ q,a q≠h q := Function.ne_iff.mp ha
    simp only [FiniteTensor.matrix,basisState,Density.pure,Matrix.vecMulVec]
    have hz : (∏ w,(if a w=h w then (1 : ℂ) else 0)*star (if b w=h w then (1 : ℂ) else 0))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])
    simpa [ha] using hz

theorem allZ_operator (q : W) (h : (allZInstruction q).Outcome) :
    (allZInstruction q).instrument.op h ()=(basisState h).matrix := by
  change FiniteTensor.matrix (fun w => zPOVM.effect (h w))=_
  exact tensor_basis_projector h

theorem basis_projector_sandwich {I : Type*} [Fintype I] [DecidableEq I] (a b : I) :
    (basisState a).matrix*(basisState b).matrix*(basisState a).matrix=
      if a=b then (basisState b).matrix else 0 := by
  ext i j
  by_cases hab : a=b
  · subst a
    simp [basisState,Density.pure,Matrix.vecMulVec,Matrix.mul_apply]
  · simp [basisState,Density.pure,Matrix.vecMulVec,Matrix.mul_apply,hab,Ne.symm hab]

theorem law_push_point {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (a : I) (f : I → O) : (FiniteLaw.point a).push f=FiniteLaw.point (f a) := by
  apply FiniteLaw.ext
  intro b
  change (∑ i,if f i=b then if i=a then (1 : ℝ) else 0 else 0)=_
  have he (i : I) : (if f i=b then if i=a then (1 : ℝ) else 0 else 0)=
      if i=a then if f a=b then 1 else 0 else 0 := by
    by_cases h : i=a <;> simp [h]
  simp_rw [he]
  simp [FiniteLaw.point,eq_comm]

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- The original fully emitted radiation marginal, in the explicitly returned
physical wire coordinates. There is no accessible interior or environment. -/
def terminalClassicalRadiation (S : LegalSchedule order) (d : D → Bool) (f : F → Bool) :
    Density (Basis (ClassicalWires D F Z)) :=
  ((S.atCut (classicalScheduleInitial d f) n).marginalRight).reindex
    (wireBasisEquiv (terminalRadiation order))

theorem terminal_classical_radiation_return (S : LegalSchedule order) (d : D → Bool) (f : F → Bool) :
    terminalClassicalRadiation S d f=(classicalConditioned (Z:=Z) d f).encode (S.cumulative n)
      (S.cumulative_isClifford n).1 := by
  unfold terminalClassicalRadiation LegalSchedule.atCut
  rw [terminal_radiation_density,S.state_physical_marginal,classicalScheduleInitial,density_tensor_marginal]

def terminalInverseWord (S : LegalSchedule order) : List (PlacedGate (ClassicalWires D F Z)) :=
  placedInverseWord ((S.compiled n).map ofCliffordGate)

theorem terminal_inverse_matrix (S : LegalSchedule order) :
    placedWordMatrix (terminalInverseWord S)=(S.cumulative n)ᴴ := by
  rw [terminalInverseWord,placedInverseWord_matrix,ofCliffordWord_matrix,S.compiled_matrix]

def terminalDecoder (S : LegalSchedule order) (q : ClassicalWires D F Z) :
    List (MultiInstruction (ClassicalWires D F Z)) :=
  gateInstructions (terminalInverseWord S)++[allZInstruction q]

/-- The inverse circuit never consumes d or the unknown formation f. -/
theorem terminal_decoder_branch (S : LegalSchedule order) (q : ClassicalWires D F Z)
    (d : D → Bool) (f : F → Bool) (h : MultiHistory (terminalDecoder S q)) :
    (multiProgram (terminalDecoder S q)).branch h (terminalClassicalRadiation S d f).matrix=
      if finalOutcome (terminalInverseWord S) (allZInstruction q) h=flagWord (classicalFlags (Z:=Z) d f)
        then (classicalConditioned (Z:=Z) d f).matrix else 0 := by
  simp only [multiProgram,Instrument.branch,krausMap,program,Fintype.sum_unique,terminalDecoder]
  rw [final_program_word,terminal_inverse_matrix,allZ_operator,terminal_classical_radiation_return]
  have hU := (S.cumulative_isClifford n).1
  let b : Basis (ClassicalWires D F Z) := finalOutcome (terminalInverseWord S) (allZInstruction q) h
  change ((basisState b).matrix*(S.cumulative n)ᴴ)*
    (S.cumulative n*(classicalConditioned (Z:=Z) d f).matrix*(S.cumulative n)ᴴ)*
      ((basisState b).matrix*(S.cumulative n)ᴴ)ᴴ=_
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    (basisState b).positive.isHermitian.eq]
  calc
    _=(basisState b).matrix*
      ((S.cumulative n)ᴴ*S.cumulative n)*(classicalConditioned (Z:=Z) d f).matrix*
      ((S.cumulative n)ᴴ*S.cumulative n)*
      (basisState b).matrix := by noncomm_ring
    _=_ := by rw [hU]; simp only [Matrix.mul_one,Matrix.one_mul]; exact basis_projector_sandwich _ _

end SixBirdsBH.Decoding
