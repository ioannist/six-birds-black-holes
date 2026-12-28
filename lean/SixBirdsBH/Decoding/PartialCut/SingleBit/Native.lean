import SixBirdsBH.Decoding.PartialCut.SingleBit.Algebra

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut.SingleBit
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Instruments
variable {W : Type*} [Fintype W] [DecidableEq W]

def HasMeasurement (p : Pauli W) : Prop := ∃ w,(axes p w).isSome
local instance (p : Pauli W) : Decidable (HasMeasurement p) := Classical.propDecidable _

/-- Empty support is a classical scalar branch: it pays no quantum step. -/
def nativeProgram (p : Pauli W) :
    (word : List (MultiInstruction W)) × (MultiHistory word → Bool) :=
  if h : HasMeasurement p then
    ⟨layerInstructions (rotationLayers p)++[.measure ⟨axes p,h⟩],
      fun history => signBit p ^^ outcomeParity p
        (layerFinalOutcome (rotationLayers p) (.measure ⟨axes p,h⟩) history)⟩
  else ⟨[],fun _ => signBit p⟩

theorem nativeProgram_of_measurement (p : Pauli W) (hm : HasMeasurement p) :
    nativeProgram p=⟨layerInstructions (rotationLayers p)++[.measure ⟨axes p,hm⟩],
      fun history => signBit p ^^ outcomeParity p
        (layerFinalOutcome (rotationLayers p) (.measure ⟨axes p,hm⟩) history)⟩ := by
  unfold nativeProgram
  exact dif_pos hm

theorem nativeProgram_of_scalar (p : Pauli W) (hm : ¬HasMeasurement p) :
    nativeProgram p=⟨[],fun _ => signBit p⟩ := by
  unfold nativeProgram
  exact dif_neg hm

def nativeWord (p : Pauli W) := (nativeProgram p).1
def nativeDecode (p : Pauli W) : MultiHistory (nativeWord p) → Bool := (nativeProgram p).2

theorem bitSign_xor (a b : Bool) : bitSign (a ^^ b)=bitSign a*bitSign b := by
  cases a <;> cases b <;> norm_num [bitSign]

theorem no_measurement_bits (p : Pauli W) (h : ¬HasMeasurement p) (w : W) :
    p.x w=false ∧ p.z w=false := by
  have hn : ¬(axes p w).isSome := fun hw => h ⟨w,hw⟩
  cases hx : p.x w <;> cases hz : p.z w <;> simp [axes,localAxis,hx,hz] at hn ⊢

theorem no_measurement_matrix (p : Pauli W) (h : ¬HasMeasurement p) :
    p.matrix=signedFactor p • (1 : CMatrix (Basis W) (Basis W)) := by
  have hx : p.x=fun _ => false := funext (fun w => (no_measurement_bits p h w).1)
  have hz : p.z=fun _ => false := funext (fun w => (no_measurement_bits p h w).2)
  simp [Pauli.matrix,signedFactor,ySet,hx,hz,qubitPauli,FiniteTensor.matrix_one]

theorem measured_word_eigen (p : Pauli W) (hp : p.matrixᴴ=p.matrix)
    (hm : HasMeasurement p)
    (history : MultiHistory (layerInstructions (rotationLayers p)++[.measure ⟨axes p,hm⟩])) :
    programWord MultiInstruction.instrument _ history * p.matrix =
      bitSign (signBit p ^^ outcomeParity p
        (layerFinalOutcome (rotationLayers p) (.measure ⟨axes p,hm⟩) history)) •
      programWord MultiInstruction.instrument _ history := by
  let h := layerFinalOutcome (rotationLayers p) (.measure ⟨axes p,hm⟩) history
  have hu : (rotation p)ᴴ*rotation p=1 := layer_word_isometry _
  have hr : rotation p*p.matrix = signedFactor p • ((positivePauli p).matrix*rotation p) := by
    calc
      _=(rotation p*p.matrix*(rotation p)ᴴ)*rotation p := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc,hu,Matrix.mul_one]
      _=_ := by rw [rotation_conjugates,Matrix.smul_mul]
  rw [layer_final_word]
  change (measurementKraus p h*rotation p)*p.matrix = _ • (measurementKraus p h*rotation p)
  calc
    _=measurementKraus p h*(rotation p*p.matrix) := by noncomm_ring
    _=(signedFactor p*bitSign (outcomeParity p h)) • (measurementKraus p h*rotation p) := by
      rw [hr,Matrix.mul_smul,← Matrix.mul_assoc,measurementKraus_eigen,
        Matrix.smul_mul,smul_smul]
    _=_ := by
      rw [signedFactor_sign p hp]
      change (bitSign (signBit p)*bitSign (outcomeParity p h)) • _ = _
      rw [← bitSign_xor]

/-- This is an all-column actual program operator equation. It is stronger
than a classical relation between bare Pauli labels. -/
theorem nativeWord_eigen (p : Pauli W) (hp : p.matrixᴴ=p.matrix)
    (history : MultiHistory (nativeWord p)) :
    programWord MultiInstruction.instrument (nativeWord p) history * p.matrix =
      bitSign (nativeDecode p history) • programWord MultiInstruction.instrument (nativeWord p) history := by
  revert history
  change ∀ history : MultiHistory (nativeProgram p).1,
    programWord MultiInstruction.instrument (nativeProgram p).1 history*p.matrix =
      bitSign ((nativeProgram p).2 history) • programWord MultiInstruction.instrument (nativeProgram p).1 history
  by_cases hm : HasMeasurement p
  · rw [nativeProgram_of_measurement p hm]
    intro history
    exact measured_word_eigen p hp hm history
  · rw [nativeProgram_of_scalar p hm]
    intro history
    simp only [programWord,Matrix.one_mul]
    rw [no_measurement_matrix p hm,signedFactor_sign p hp]
    rfl

theorem wrong_branch_zero (p : Pauli W) (hp : p.matrixᴴ=p.matrix)
    (ρ : Density (Basis W)) (d : Bool) (hs : p.matrix*ρ.matrix=bitSign d • ρ.matrix)
    (h : MultiHistory (nativeWord p)) (hd : nativeDecode p h≠d) :
    programWord MultiInstruction.instrument (nativeWord p) h*ρ.matrix=0 := by
  let T := programWord MultiInstruction.instrument (nativeWord p) h
  have hh : bitSign (nativeDecode p h) • (T*ρ.matrix)=bitSign d • (T*ρ.matrix) := by
    calc
      _=(T*p.matrix)*ρ.matrix := by rw [nativeWord_eigen p hp,Matrix.smul_mul]
      _=T*(p.matrix*ρ.matrix) := by noncomm_ring
      _=_ := by rw [hs,Matrix.mul_smul]
  ext i j
  have he := congrArg (fun M : CMatrix (Basis W) (Basis W) => M i j) hh
  cases hb : nativeDecode p h <;> cases hd' : d <;>
    simp only [hb,hd',ne_eq,Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,
      not_true_eq_false] at hd
  all_goals
    simp [hb,hd',bitSign,Matrix.smul_apply] at he
    change (T*ρ.matrix) i j=0
    first | linear_combination (1/2:ℂ)*he | linear_combination (-1/2:ℂ)*he

theorem nativeReadout_point (p : Pauli W) (hp : p.matrixᴴ=p.matrix)
    (ρ : Density (Basis W)) (d : Bool) (hs : p.matrix*ρ.matrix=bitSign d • ρ.matrix) :
    multiReadout (nativeWord p) (nativeDecode p) ρ=FiniteLaw.point d := by
  have hz (b : Bool) (hb : b≠d) : (multiReadout (nativeWord p) (nativeDecode p) ρ).mass b=0 := by
    change (∑ h,if nativeDecode p h=b then (multiProgram (nativeWord p)).probability h ρ else 0)=0
    apply Finset.sum_eq_zero
    intro h _
    split_ifs with he
    · have hw := wrong_branch_zero p hp ρ d hs h (by simpa [he] using hb)
      simp [Instrument.probability,Instrument.branch,krausMap,multiProgram,program,hw]
    · rfl
  apply FiniteLaw.ext
  intro b
  have ht := (multiReadout (nativeWord p) (nativeDecode p) ρ).total
  cases d <;> cases b <;> simp_all [FiniteLaw.point,Fintype.sum_bool]

theorem nativeWord_bill (p : Pauli W) :
    multiGateDepth (nativeWord p)≤1 ∧ multiMeasurementRounds (nativeWord p)≤1 ∧
    multiDepth (nativeWord p)≤2 ∧ multiGateCount (nativeWord p)≤Fintype.card W ∧
    multiTCount (nativeWord p)=0 := by
  unfold nativeWord nativeProgram
  split
  · dsimp only
    have hl := rotationLayers_length p
    have hg := rotationLayers_gate_count p
    have hT (s : Finset W) (hs : s.Nonempty) :
        (MultiInstruction.gates (sdgLayer s hs)).tCount=0 := by
      change ∑ g∈sdgPlacements s,g.tCost=0
      apply Finset.sum_eq_zero
      intro g hg
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hg
      rfl
    unfold rotationLayers at hl hg ⊢
    split <;>
      simp_all [layerInstructions,multiGateDepth,multiMeasurementRounds,multiDepth,
        multiGateCount,multiTCount,MultiInstruction.isGate,MultiInstruction.gateCount,hT]
    all_goals rfl

  · simp [multiGateDepth,multiMeasurementRounds,multiDepth,multiGateCount,multiTCount]

/-- Abstract word packaging isolates the zero-ancilla chart before the
concrete dependent program is substituted. -/
def codeOfWord (word : List (MultiInstruction W)) (hw : multiDepth word≤2)
    (decode : MultiHistory word → Bool) : MultiCode W Bool 0 2 := by
  refine ⟨⟨0,by omega⟩,?_,?_⟩
  · exact ⟨word,(mem_multiBoundedWords word 2).mpr hw⟩
  · exact ⟨∅,decode⟩

theorem codeOfWord_readout (word : List (MultiInstruction W)) (hw : multiDepth word≤2)
    (decode : MultiHistory word → Bool) (ρ : Density (Basis W)) :
    codeReadout (codeOfWord word hw decode) ρ=multiReadout word decode ρ := by
  change realizedReadout 0 word ∅ decode ρ=multiReadout word decode ρ
  exact zero_ancilla_readout word ∅ decode ρ

def nativeCode (p : Pauli W) : MultiCode W Bool 0 2 :=
  codeOfWord (nativeWord p) (nativeWord_bill p).2.2.1 (nativeDecode p)

theorem nativeCode_point (p : Pauli W) (hp : p.matrixᴴ=p.matrix)
    (ρ : Density (Basis W)) (d : Bool) (hs : p.matrix*ρ.matrix=bitSign d • ρ.matrix) :
    codeReadout (nativeCode p) ρ=FiniteLaw.point d := by
  rw [nativeCode,codeOfWord_readout]
  exact nativeReadout_point p hp ρ d hs

end SixBirdsBH.Decoding.PartialCut.SingleBit
#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.nativeWord_eigen
#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.nativeReadout_point
#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.nativeWord_bill
#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.nativeCode_point
