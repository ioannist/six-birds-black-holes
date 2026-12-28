import SixBirdsBH.Recovery.PhysicalChannels
import SixBirdsBH.Evaporation.CliffordCircuit

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

/-- One wire, zero fresh ancillas, one retained output; no measurements or
classical postprocessing. A nonempty parallel layer has exactly one gate. -/
inductive OneGate where
  | h | s | sdg | x | z | t | tdg
  deriving DecidableEq, Fintype

def tMatrix : CMatrix Qubit Qubit :=
  !![1,0;0,hadamardCoefficient*(1+Complex.I)]

def OneGate.matrix : OneGate → CMatrix Qubit Qubit
  | .h => SingleClifford.h.matrix hadamardCoefficient
  | .s => SingleClifford.s.matrix hadamardCoefficient
  | .sdg => SingleClifford.sdg.matrix hadamardCoefficient
  | .x => xMatrix
  | .z => zMatrix
  | .t => tMatrix
  | .tdg => tMatrixᴴ

theorem tMatrix_isometry : IsEncoding tMatrix := by
  have hr := hadamardCoefficient_norm
  change (starRingEnd ℂ) hadamardCoefficient*hadamardCoefficient=(1/2:ℂ) at hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [IsEncoding,tMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,
      map_mul,map_add] <;> ring_nf <;> norm_num [Complex.I_sq] <;> linear_combination 2*hr

theorem OneGate.isometry (g : OneGate) : IsEncoding g.matrix := by
  cases g
  · exact SingleClifford.h.isometry _ hadamardCoefficient_norm
  · exact SingleClifford.s.isometry _ hadamardCoefficient_norm
  · exact SingleClifford.sdg.isometry _ hadamardCoefficient_norm
  · exact SingleClifford.x.isometry _ hadamardCoefficient_norm
  · exact SingleClifford.z.isometry _ hadamardCoefficient_norm
  · exact tMatrix_isometry
  · change (tMatrixᴴ)ᴴ*tMatrixᴴ=1
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp tMatrix_isometry

def OneGate.inverse : OneGate → OneGate
  | .h => .h | .s => .sdg | .sdg => .s | .x => .x | .z => .z | .t => .tdg | .tdg => .t

theorem hadamardCoefficient_star : star hadamardCoefficient=hadamardCoefficient := by
  simp [hadamardCoefficient,Complex.star_def]

theorem OneGate.inverse_matrix (g : OneGate) : g.inverse.matrix=g.matrixᴴ := by
  cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [OneGate.inverse,OneGate.matrix,SingleClifford.matrix,xMatrix,zMatrix,
      Matrix.conjTranspose_apply,hadamardCoefficient_star]

def oneWordMatrix : List OneGate → CMatrix Qubit Qubit
  | [] => 1
  | g::gs => oneWordMatrix gs*g.matrix

theorem oneWordMatrix_isometry (w : List OneGate) : IsEncoding (oneWordMatrix w) := by
  induction w with
  | nil => simp [oneWordMatrix,IsEncoding]
  | cons g gs ih =>
    change (oneWordMatrix gs*g.matrix)ᴴ*(oneWordMatrix gs*g.matrix)=1
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (oneWordMatrix gs)ᴴ,
      ih,Matrix.one_mul]
    exact g.isometry

theorem oneWordMatrix_append (u v : List OneGate) :
    oneWordMatrix (u++v)=oneWordMatrix v*oneWordMatrix u := by
  induction u with
  | nil => simp [oneWordMatrix]
  | cons g gs ih => simp [oneWordMatrix,ih,Matrix.mul_assoc]

def oneWordChannel (w : List OneGate) : KrausFamily Qubit Qubit Unit :=
  isometryFamily (oneWordMatrix w) (oneWordMatrix_isometry w)

def oneDepth (w : List OneGate) : ℕ := w.length

def oneTCount (w : List OneGate) : ℕ := w.countP (fun g => g==.t || g==.tdg)

/-- Every exact serial depth, without semantic pruning or deduplication. -/
def oneExactCodes : ℕ → Finset (List OneGate)
  | 0 => {[]}
  | d+1 => Finset.univ.biUnion (fun g => (oneExactCodes d).image (g::·))

theorem mem_oneExactCodes (w : List OneGate) (d : ℕ) : w∈oneExactCodes d ↔ w.length=d := by
  induction d generalizing w with
  | zero => simp [oneExactCodes]
  | succ d ih =>
    cases w with
    | nil => simp [oneExactCodes]
    | cons g gs => simp [oneExactCodes,ih]

def oneBoundedCodes (d : ℕ) : Finset (List OneGate) :=
  (Finset.range (d+1)).biUnion oneExactCodes

theorem mem_oneBoundedCodes (w : List OneGate) (d : ℕ) :
    w∈oneBoundedCodes d ↔ oneDepth w≤d := by
  simp only [oneBoundedCodes,Finset.mem_biUnion,Finset.mem_range,mem_oneExactCodes,oneDepth]
  constructor
  · rintro ⟨n,hn,rfl⟩; omega
  · intro h; exact ⟨w.length,by omega,rfl⟩

theorem one_depth_zero_iff (w : List OneGate) : oneDepth w=0 ↔ w=[] := by
  simp [oneDepth]

end SixBirdsBH.Decoding
