import SixBirdsBH.Decoding.Language
import SixBirdsBH.Evaporation.CliffordGateSemantics
import SixBirdsBH.Evaporation.ScheduleCompiler

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Finite placement alphabet. Distinct CX endpoints are part of the syntax. -/
inductive PlacedGate (W : Type*) where
  | single (gate : OneGate) (wire : W)
  | cx (pair : {p : W × W // p.1≠p.2})
  deriving DecidableEq

def placedGateEquiv : PlacedGate W ≃ ((OneGate × W) ⊕ {p : W × W // p.1≠p.2}) where
  toFun
    | .single g q => .inl (g,q)
    | .cx p => .inr p
  invFun
    | .inl p => .single p.1 p.2
    | .inr p => .cx p
  left_inv g := by cases g <;> rfl
  right_inv g := by cases g <;> rfl

instance placedGateFintype : Fintype (PlacedGate W) := Fintype.ofEquiv _ placedGateEquiv.symm

/-- Logical support is independent of enumeration/typeclass instances. -/
def PlacedGate.touches : PlacedGate W → W → Prop
  | .single _ q,p => p=q
  | .cx q,p => p=q.val.1 ∨ p=q.val.2

def PlacedGate.support : PlacedGate W → Finset W
  | .single _ q => {q}
  | .cx p => {p.val.1,p.val.2}

def embedSingle (g : OneGate) (q : W) : CMatrix (Basis W) (Basis W) :=
  relocate (wireBasisEquiv (singleSplit q))
    (tensorOnSum (relocate unitBasisEquiv.symm g.matrix) 1)

theorem embedSingle_isometry (g : OneGate) (q : W) : IsEncoding (embedSingle g q) := by
  apply relocate_isometry
  apply relocate_isometry
  exact local_product_isometry _ _ (relocate_isometry _ _ g.isometry) (by simp [IsEncoding])

def PlacedGate.matrix : PlacedGate W → CMatrix (Basis W) (Basis W)
  | .single g q => embedSingle g q
  | .cx p => (CliffordGate.cx p.val.1 p.val.2 p.property).matrix

theorem PlacedGate.isometry (g : PlacedGate W) : IsEncoding g.matrix := by
  cases g with
  | single g q => exact embedSingle_isometry g q
  | cx p => exact (CliffordGate.cx p.val.1 p.val.2 p.property).isClifford.1

def PlacedGate.inverse : PlacedGate W → PlacedGate W
  | .single g q => .single g.inverse q
  | .cx p => .cx p

theorem cxMatrix_adjoint : cxMatrixᴴ=cxMatrix := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [cxMatrix,Matrix.conjTranspose_apply]

theorem PlacedGate.inverse_matrix (g : PlacedGate W) : g.inverse.matrix=g.matrixᴴ := by
  cases g with
  | single g q =>
    simp only [PlacedGate.inverse,PlacedGate.matrix,embedSingle,g.inverse_matrix,tensorOnSum,
      ← relocate_adjoint,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  | cx p =>
    simp only [PlacedGate.inverse,PlacedGate.matrix,CliffordGate.matrix,tensorOnSum,
      ← relocate_adjoint,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      cxWireMatrix,← relocate_adjoint,cxMatrix_adjoint]

def placedWordMatrix : List (PlacedGate W) → CMatrix (Basis W) (Basis W)
  | [] => 1
  | g::w => placedWordMatrix w*g.matrix

theorem placedWord_isometry (w : List (PlacedGate W)) : IsEncoding (placedWordMatrix w) := by
  induction w with
  | nil => simp [placedWordMatrix,IsEncoding]
  | cons g w ih =>
    change (placedWordMatrix w*g.matrix)ᴴ*(placedWordMatrix w*g.matrix)=1
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (placedWordMatrix w)ᴴ,
      ih,Matrix.one_mul]
    exact g.isometry

theorem placedWord_append (u v : List (PlacedGate W)) :
    placedWordMatrix (u++v)=placedWordMatrix v*placedWordMatrix u := by
  induction u with
  | nil => simp [placedWordMatrix]
  | cons g u ih => simp [placedWordMatrix,ih,Matrix.mul_assoc]

def placedInverseWord (w : List (PlacedGate W)) : List (PlacedGate W) := w.reverse.map PlacedGate.inverse

theorem placedInverseWord_matrix (w : List (PlacedGate W)) :
    placedWordMatrix (placedInverseWord w)=(placedWordMatrix w)ᴴ := by
  induction w with
  | nil => simp [placedInverseWord,placedWordMatrix]
  | cons g w ih =>
    simp only [placedInverseWord,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      placedWord_append,placedWordMatrix,Matrix.one_mul,PlacedGate.inverse_matrix,
      Matrix.conjTranspose_mul]
    exact congrArg (fun U => g.matrixᴴ*U) ih

def ofSingleClifford : SingleClifford → OneGate
  | .h => .h | .s => .s | .sdg => .sdg | .x => .x | .z => .z

def ofCliffordGate : CliffordGate W → PlacedGate W
  | .single g q => .single (ofSingleClifford g) q
  | .cx c t h => .cx ⟨(c,t),h⟩

theorem ofCliffordGate_matrix (g : CliffordGate W) : (ofCliffordGate g).matrix=g.matrix := by
  cases g with
  | single g q => cases g <;> rfl
  | cx c t h => rfl

theorem ofCliffordWord_matrix (w : List (CliffordGate W)) :
    placedWordMatrix (w.map ofCliffordGate)=cliffordCircuitMatrix w := by
  induction w with
  | nil => rfl
  | cons g w ih => simp [placedWordMatrix,cliffordCircuitMatrix,ih,ofCliffordGate_matrix]

def PlacedGate.tCost : PlacedGate W → ℕ
  | .single .t _ | .single .tdg _ => 1
  | _ => 0

theorem ofCliffordGate_no_T (g : CliffordGate W) : (ofCliffordGate g).tCost=0 := by
  cases g with
  | single g q => cases g <;> rfl
  | cx _ _ _ => rfl

end SixBirdsBH.Decoding
