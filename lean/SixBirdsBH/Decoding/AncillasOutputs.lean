import SixBirdsBH.Decoding.MultiwirePrograms
import SixBirdsBH.Recovery.PhysicalChannels

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Instruments.Instrument
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {I J O Ω K L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype Ω] [DecidableEq Ω] [Fintype K] [Fintype L]

def ofChannel (C : KrausFamily I O K) : Instrument I O Unit K where
  op _ k := C.op k
  complete := by simpa only [Fintype.sum_unique] using C.complete

theorem leading_channel_probability (C : KrausFamily I J K) (M : Instrument J O Ω L)
    (ω : Ω) (ρ : Density I) :
    ((ofChannel C).comp M).probability ((),ω) ρ=M.probability ω (C.apply ρ) := by
  rw [probability,comp_branch]
  rfl

theorem trailing_channel_probability (M : Instrument I J Ω K) (C : KrausFamily J O L)
    (ω : Ω) (ρ : Density I) :
    (M.comp (ofChannel C)).probability (ω,()) ρ=M.probability ω ρ := by
  simpa only [Fintype.sum_unique] using M.comp_probability_first (ofChannel C) ρ ω

end SixBirdsBH.Instruments.Instrument

namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

/-- The zero-ancilla branch uses the original wire type exactly. -/
def AncillaWires (W : Type u) : ℕ → Type u
  | 0 => W
  | a+1 => W ⊕ Fin (a+1)

instance ancillaWireFintype (a : ℕ) : Fintype (AncillaWires W a) := by
  cases a with
  | zero => exact inferInstanceAs (Fintype W)
  | succ a => exact inferInstanceAs (Fintype (W ⊕ Fin (a+1)))
instance ancillaWireDecidable (a : ℕ) : DecidableEq (AncillaWires W a) := by
  cases a with
  | zero => exact inferInstanceAs (DecidableEq W)
  | succ a => exact inferInstanceAs (DecidableEq (W ⊕ Fin (a+1)))

def ancillaPrepare : (a : ℕ) → KrausFamily (Basis W) (Basis (AncillaWires W a)) Unit
  | 0 => isometryFamily (1 : CMatrix (Basis W) (Basis W)) (by simp [IsEncoding])
  | a+1 => appendBasisFamily (sumBasisEquiv W (Fin (a+1))) (zeroWord (Fin (a+1)))

def outputChart (s : Finset W) : Basis W ≃ (Basis (Selected s) × Basis (Unselected s)) where
  toFun b := (fun p => b p.val,fun p => b p.val)
  invFun b p := if hp : p∈s then b.1 ⟨p,hp⟩ else b.2 ⟨p,hp⟩
  left_inv b := by funext p; by_cases hp : p∈s <;> simp [hp]
  right_inv b := by
    apply Prod.ext <;> funext p <;> simp [p.property]

def outputFamily (s : Finset W) : KrausFamily (Basis W) (Basis (Selected s)) (Basis (Unselected s)) :=
  traceFamily (outputChart s)

theorem output_reference {R : Type*} [Fintype R] [DecidableEq R]
    (s : Finset W) (ρ : Density (R × Basis W)) :
    ((outputFamily s).withReference R).apply ρ=
      (ρ.reindex (referenceTraceChart R (outputChart s))).marginalRight :=
  traceFamily_reference _ _

/-- Fresh zero ancillas, the actual program, then actual output selection and
trace. The full program history is retained; dummy channel outcomes are Unit. -/
def realizedProgram (a : ℕ) (w : List (MultiInstruction (AncillaWires W a)))
    (out : Finset (AncillaWires W a)) :=
  ((Instrument.ofChannel (ancillaPrepare (W:=W) a)).comp (multiProgram w)).comp
    (Instrument.ofChannel (outputFamily out))

def realizedReadout {B : Type*} [Fintype B] [DecidableEq B] (a : ℕ)
    (w : List (MultiInstruction (AncillaWires W a))) (out : Finset (AncillaWires W a))
    (decode : MultiHistory w → B) (ρ : Density (Basis W)) : FiniteLaw B :=
  ((realizedProgram a w out).outcomeLaw ρ).push (fun h => decode h.1.2)

/-- Output discarding cannot change the already retained classical law. -/
theorem realized_readout_return {B : Type*} [Fintype B] [DecidableEq B] (a : ℕ)
    (w : List (MultiInstruction (AncillaWires W a))) (out : Finset (AncillaWires W a))
    (decode : MultiHistory w → B) (ρ : Density (Basis W)) :
    realizedReadout a w out decode ρ=multiReadout w decode ((ancillaPrepare a).apply ρ) := by
  apply FiniteLaw.ext
  intro b
  change (∑ h : (Unit × MultiHistory w) × Unit,
    if decode h.1.2=b then (realizedProgram a w out).probability h ρ else 0)=_
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,realizedProgram]
  change (∑ h : MultiHistory w,if decode h=b then
    (((Instrument.ofChannel (ancillaPrepare (W:=W) a)).comp (multiProgram w)).comp
      (Instrument.ofChannel (outputFamily out))).probability (((),h),()) ρ else 0)=_
  simp only [Instrument.trailing_channel_probability,Instrument.leading_channel_probability]
  rfl

theorem zero_ancilla_prepare (ρ : Density (Basis W)) : (ancillaPrepare (W:=W) 0).apply ρ=ρ := by
  rw [ancillaPrepare,isometryFamily_apply]
  apply density_ext
  simp [Density.encode]

theorem zero_ancilla_readout {B : Type*} [Fintype B] [DecidableEq B]
    (w : List (MultiInstruction W)) (out : Finset W) (decode : MultiHistory w → B)
    (ρ : Density (Basis W)) : realizedReadout 0 w out decode ρ=multiReadout w decode ρ := by
  rw [realized_readout_return,zero_ancilla_prepare]

/-- Finite width/ancilla/depth/output language, with every free classical map. -/
def MultiCode (W B : Type*) [Fintype W] [DecidableEq W] [Fintype B] (ancillas depth : ℕ) :=
  (a : Fin (ancillas+1)) ×
    (w : {w : List (MultiInstruction (AncillaWires W a.val)) // w∈multiBoundedWords depth}) ×
      (Finset (AncillaWires W a.val) × (MultiHistory w.val → B))

instance multiCodeFintype {B : Type*} [Fintype B] (a d : ℕ) : Fintype (MultiCode W B a d) := by
  unfold MultiCode
  exact inferInstance

def codeReadout {B : Type*} [Fintype B] [DecidableEq B] {a d : ℕ}
    (c : MultiCode W B a d) (ρ : Density (Basis W)) : FiniteLaw B :=
  realizedReadout c.1.val c.2.1.val c.2.2.1 c.2.2.2 ρ

theorem multi_code_coverage {B : Type*} [Fintype B] (a cap depth : ℕ) (ha : a≤cap)
    (w : List (MultiInstruction (AncillaWires W a))) (hw : multiDepth w≤depth)
    (out : Finset (AncillaWires W a)) (decode : MultiHistory w → B) :
    ∃ c : MultiCode W B cap depth,c.1.val=a ∧ HEq c.2.1.val w ∧
      HEq c.2.2.1 out ∧ HEq c.2.2.2 decode :=
  ⟨⟨⟨a,by omega⟩,⟨w,(mem_multiBoundedWords w depth).mpr hw⟩,out,decode⟩,
    rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

end SixBirdsBH.Decoding
