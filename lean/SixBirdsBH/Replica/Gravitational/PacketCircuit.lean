import SixBirdsBH.Replica.Gravitational.EulerGaussianReceiver
import SixBirdsBH.Evaporation.FiniteBell
import SixBirdsQGGR.Foundation.BasisEncoding
import SixBirdsQGGR.Foundation.PartialTraceTransport
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Spectrum

/-! Native packet words on the complete activated carrier. The only parameter
of a word after compilation is the single physical 8 by 10 draw. -/
noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Replica.Gravitational.PacketCircuit
open SixBirdsQGGR Evaporation EulerGaussianReceiver
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1500000

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

structure Circuit (I J : Type) [Fintype J] [DecidableEq I] where
  run : Physical → CMatrix J I
  iso : ∀ X, IsEncoding (run X)
  cont : Continuous run

namespace Circuit

def embed (e : A ↪ B) : Circuit A B where
  run _ := basisEncoding e
  iso _ := basisEncoding_isometry _ e.injective
  cont := continuous_const

def thenDo (f : Circuit A B) (g : Circuit B C) : Circuit A C where
  run X := g.run X * f.run X
  iso X := by
    unfold IsEncoding
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (g.run X)ᴴ,
      g.iso X,Matrix.one_mul,f.iso X]
  cont := g.cont.matrix_mul f.cont

def adj (f : Circuit A A) : Circuit A A where
  run X := (f.run X)ᴴ
  iso X := by
    have hu := Matrix.mem_unitaryGroup_iff'.mpr (f.iso X)
    simpa only [IsEncoding,Matrix.conjTranspose_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hu
  cont := f.cont.matrix_conjTranspose

def keep (f : Circuit A B) (R : Type) [Fintype R] [DecidableEq R] :
    Circuit (A × R) (B × R) where
  run X := f.run X ⊗ₖ (1 : CMatrix R R)
  iso X := local_product_isometry _ _ (f.iso X) (by simp [IsEncoding])
  cont := continuous_matrix fun i j => (f.cont.matrix_elem i.1 j.1).mul continuous_const

def idle (A : Type) [Fintype A] [DecidableEq A] : Circuit A A :=
  ⟨fun _ => 1, fun _ => by simp [IsEncoding], continuous_const⟩

open scoped Matrix.Norms.L2Operator in
def expGate (H : Physical → CMatrix A A) (hh : ∀ X, (H X).IsHermitian)
    (hc : Continuous H) (t : ℝ) : Circuit A A where
  run X := NormedSpace.exp (((-t:ℂ)*Complex.I) • H X)
  iso X := by
    letI : NormedAlgebra ℚ (CMatrix A A) := NormedAlgebra.restrictScalars ℚ ℂ _
    have hs : ((-t:ℂ)*Complex.I) • H X ∈ skewAdjoint (CMatrix A A) := by
      rw [skewAdjoint.mem_iff]
      simp [star_smul,show star (H X) = H X from hh X,neg_smul]
    exact Matrix.mem_unitaryGroup_iff'.mp (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hs)
  cont := by
    letI : NormedAlgebra ℚ (CMatrix A A) := NormedAlgebra.restrictScalars ℚ ℂ _
    exact NormedSpace.exp_continuous.comp (continuous_const.smul hc)

end Circuit

abbrev Carrier := Cols ⊕ Rows

inductive Side | frame | diary

/-- B keeps the first eight columns, C the last two. The other label
summand remains in the evolution, including after an imperfect transfer. -/
def columns (s : Side) (X : Physical) : Physical :=
  fun i j => match s,j with
  | .frame, .inl b => X i (.inl b)
  | .diary, .inr c => X i (.inr c)
  | _, _ => 0

def native (s : Side) (X : Physical) : CMatrix Carrier Carrier :=
  Matrix.fromBlocks 0 (columns s X)ᴴ (columns s X) 0

theorem native_hermitian (s : Side) (X : Physical) : (native s X).IsHermitian := by
  simp [native, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]

theorem native_cont (s : Side) : Continuous (native s) := by
  have hc : Continuous (columns s) := by
    apply continuous_matrix
    intro i j
    cases s <;> cases j <;> first | exact continuous_const | exact continuous_id.matrix_elem i _
  apply continuous_matrix
  intro i j
  cases i <;> cases j
  · exact continuous_const
  · exact hc.matrix_conjTranspose.matrix_elem _ _
  · exact hc.matrix_elem _ _
  · exact continuous_const

def grade : CMatrix Carrier Carrier :=
  Matrix.fromBlocks (1 : CMatrix Cols Cols) 0 0 (-1 : CMatrix Rows Rows)

theorem grade_hermitian : grade.IsHermitian := by
  simp [grade, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]

inductive Pulse
| transfer (area : ℝ)
| phase (area : ℝ)

/-- Chronological order, with signed areas and the same grading on both sides. -/
def word (s : Side) : List Pulse → Circuit Carrier Carrier
  | [] => .idle _
  | .transfer t :: rest =>
    (Circuit.expGate (native s) (native_hermitian s) (native_cont s) t).thenDo (word s rest)
  | .phase t :: rest =>
    (Circuit.expGate (fun _ => grade) (fun _ => grade_hermitian) continuous_const t).thenDo
      (word s rest)

theorem complete_word (s : Side) (l : List Pulse) : Continuous (word s l).run ∧
    ∀ X, (word s l).run X ∈ Matrix.unitaryGroup Carrier ℂ :=
  ⟨(word s l).cont,fun X => Matrix.mem_unitaryGroup_iff'.mpr ((word s l).iso X)⟩

#print axioms Circuit.expGate
#print axioms native_hermitian
#print axioms native_cont
#print axioms grade_hermitian
#print axioms complete_word
end SixBirdsBH.Replica.Gravitational.PacketCircuit
