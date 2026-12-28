import SixBirdsBH.Access.TomographyEffects
import SixBirdsBH.Access.PhaseLayers

noncomputable section
set_option maxHeartbeats 800000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Decoding
variable {W : Type*} [Fintype W] [DecidableEq W]

def localFrame (a : Fin 4) : CMatrix Qubit Qubit := if a=2 then OneGate.sdg.matrix else 1
def frameMatrix (s : W → Fin 4) : CMatrix (Basis W) (Basis W) :=
  FiniteTensor.matrix (fun w => localFrame (s w))

theorem frame_matrix_diagonal (s : W → Fin 4) : frameMatrix s=Matrix.diagonal (frameValue s) := by
  have he (w : W) : localFrame (s w)=Matrix.diagonal (fun b => if s w=2 then sdgValue b else 1) := by
    by_cases h : s w=2
    · simp [localFrame,h,sdg_diagonal]
    · simp [localFrame,h]
  unfold frameMatrix
  simp_rw [he]
  rw [FiniteTensor.matrix_diagonal]
  congr 1
  funext b
  simp [frameValue,yWires,Finset.prod_filter]

theorem frame_without_y (s : W → Fin 4) (h : ¬∃ w,s w=2) : frameMatrix s=1 := by
  have he : ∀ w,s w≠2 := by simpa using h
  unfold frameMatrix
  simp_rw [localFrame,if_neg (he _)]
  exact FiniteTensor.matrix_one

def tomographyAxis (a : Fin 4) : MeasurementAxis := if a=1 ∨ a=2 then .x else .z

def tomographyRound (q : W) (s : W → Fin 4) : PauliRound W :=
  ⟨fun w => some (tomographyAxis (s w)),⟨q,rfl⟩⟩

def baseEffect (s : W → Fin 4) (b : Basis W) : CMatrix (Basis W) (Basis W) :=
  FiniteTensor.matrix (fun w => (tomographyAxis (s w)).povm.effect (b w))

def framedProgram (g : Option (GateLayer W)) (q : W) (s : W → Fin 4) : List (MultiInstruction W) :=
  match g with
  | none => [.measure (tomographyRound q s)]
  | some g => [.gates g,.measure (tomographyRound q s)]

def framedOutcome : (g : Option (GateLayer W)) → (q : W) → (s : W → Fin 4) →
    MultiHistory (framedProgram g q s) ≃ Basis W
  | none,_,_ =>
      { toFun := Prod.fst
        invFun := fun b => (b,PUnit.unit)
        left_inv := fun h => by rcases h with ⟨b,z⟩; cases z; rfl
        right_inv := fun _ => rfl }
  | some _,_,_ =>
      { toFun := fun h => h.2.1
        invFun := fun b => (PUnit.unit,(b,PUnit.unit))
        left_inv := fun h => by rcases h with ⟨x,b,z⟩; cases x; cases z; rfl
        right_inv := fun _ => rfl }

def tomographyGate (s : W → Fin 4) : Option (GateLayer W) :=
  if h : ∃ w,s w=2 then some (yGateLayer s h) else none

def tomographyProgram (q : W) (s : W → Fin 4) := framedProgram (tomographyGate s) q s
def tomographyOutcome (q : W) (s : W → Fin 4) := framedOutcome (tomographyGate s) q s

theorem tomography_depth (q : W) (s : W → Fin 4) : multiDepth (tomographyProgram q s)≤2 := by
  unfold tomographyProgram
  cases tomographyGate s <;> norm_num [framedProgram,multiDepth]


theorem local_frame_effect (a : Fin 4) (b : Qubit) :
    (localFrame a)ᴴ*(tomographyAxis a).povm.effect b*localFrame a=(localTomographyPOVM a).effect b := by
  have hs : OneGate.sdg.matrixᴴ=OneGate.s.matrix := (OneGate.inverse_matrix OneGate.sdg).symm
  have ht : OneGate.s.matrixᴴ=OneGate.sdg.matrix := (OneGate.inverse_matrix OneGate.s).symm
  fin_cases a <;> simp [localFrame,tomographyAxis,localTomographyPOVM,rotatePOVM,MeasurementAxis.povm,hs,ht]

theorem base_effect_square (s : W → Fin 4) (b : Basis W) : baseEffect s b*baseEffect s b=baseEffect s b := by
  unfold baseEffect
  rw [← FiniteTensor.matrix_mul]
  congr 1
  funext w
  exact MeasurementAxis.projective _ _

theorem base_effect_adjoint (s : W → Fin 4) (b : Basis W) : (baseEffect s b)ᴴ=baseEffect s b := by
  unfold baseEffect
  rw [← FiniteTensor.matrix_conjTranspose]
  congr 1
  funext w
  exact ((tomographyAxis (s w)).povm.positive (b w)).isHermitian.eq

theorem frame_effect (s : W → Fin 4) (b : Basis W) :
    (frameMatrix s)ᴴ*baseEffect s b*frameMatrix s=(tomographyPOVM s).effect b := by
  simp only [frameMatrix,baseEffect,← FiniteTensor.matrix_conjTranspose,← FiniteTensor.matrix_mul]
  simp_rw [local_frame_effect]
  rfl

theorem framed_word (g : Option (GateLayer W)) (q : W) (s : W → Fin 4)
    (h : MultiHistory (framedProgram g q s)) :
    programWord MultiInstruction.instrument (framedProgram g q s) h=
      baseEffect s (framedOutcome g q s h)*(g.elim 1 gateLayerMatrix) := by
  cases g with
  | none =>
    change 1*baseEffect s h.1=baseEffect s h.1*1
    rw [Matrix.one_mul,Matrix.mul_one]
  | some g =>
    change (1*baseEffect s h.2.1)*gateLayerMatrix g=baseEffect s h.2.1*gateLayerMatrix g
    rw [Matrix.one_mul]

theorem tomography_gate_matrix (s : W → Fin 4) : (tomographyGate s).elim 1 gateLayerMatrix=frameMatrix s := by
  unfold tomographyGate
  split_ifs with hy
  · exact (y_layer_diagonal s hy).trans (frame_matrix_diagonal s).symm
  · exact (frame_without_y s hy).symm

theorem tomography_word (q : W) (s : W → Fin 4) (h : MultiHistory (tomographyProgram q s)) :
    programWord MultiInstruction.instrument (tomographyProgram q s) h=
      baseEffect s (tomographyOutcome q s h)*frameMatrix s := by
  exact (framed_word (tomographyGate s) q s h).trans (by rw [tomography_gate_matrix]; rfl)


theorem tomography_word_effect (q : W) (s : W → Fin 4) (h : MultiHistory (tomographyProgram q s)) :
    ((multiProgram (tomographyProgram q s)).op h ())ᴴ*(multiProgram (tomographyProgram q s)).op h ()=
      (tomographyPOVM s).effect (tomographyOutcome q s h) := by
  change (programWord MultiInstruction.instrument _ h)ᴴ*programWord MultiInstruction.instrument _ h=_
  rw [tomography_word,Matrix.conjTranspose_mul,base_effect_adjoint]
  calc
    _=(frameMatrix s)ᴴ*(baseEffect s (tomographyOutcome q s h)*baseEffect s (tomographyOutcome q s h))*frameMatrix s := by noncomm_ring
    _=_ := by rw [base_effect_square,frame_effect]

theorem tomography_probability (q : W) (s : W → Fin 4) (h : MultiHistory (tomographyProgram q s))
    (ρ : Density (Basis W)) :
    (multiProgram (tomographyProgram q s)).probability h ρ=
      outcomeProbability (tomographyPOVM s) (tomographyOutcome q s h) ρ := by
  unfold Instrument.probability Instrument.branch krausMap
  simp only [Fintype.sum_unique]
  rw [Matrix.trace_mul_cycle,tomography_word_effect]
  rfl

end SixBirdsBH.Access
