import SixBirdsBH.Closure.Approximate.ReceiverSlots

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Prediction
open SixBirdsBH.Recovery SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational
open NativeLaw SelectedEntropy127 PolarReceiverAlignment PolarReceiverSpectrum
  PolarReceiverChannel PolarReceiverMetric PolarReceiverCalibration PolarReceiverNativeSynth ReceiverNumericCap
open scoped Matrix Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
variable {W : Type} [Fintype W] [DecidableEq W]

def occupied {I J : Type} [Fintype I] [DecidableEq I]
    (e : CMatrix I J) (P : CMatrix I I) (a : ℝ) :=
  eᴴ * (NormedSpace.exp ((-Complex.I * (π*(a:ℂ))) • P) * e)

def pair := occEmbed ⊗ₖ occEmbed

theorem single_iso : occEmbedᴴ * occEmbed = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three,occEmbed,
    Matrix.conjTranspose_apply,Matrix.one_apply]

theorem pair_iso : pairᴴ * pair = 1 := by
  rw [pair,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,single_iso,
    Matrix.one_kronecker_one]

def scalar : NativeSingle → CMatrix Qubit Qubit
 | .h => occupied occEmbed occProjH 1
 | .s => occupied occEmbed occProjS (3/2)
 | .t => occupied occEmbed occProjT (7/4)

theorem primitive :
    (∀ g : NativeSingle, scalar g = g.toOne.matrix) ∧ occupied pair occProjCX 1 = cxMatrix := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h,s,t,x⟩ := occupied_cell_native_generators_and_exponentials
  constructor
  · intro g
    cases g with
    | h => rw [scalar,occupied,h.2,← Matrix.mul_assoc,single_iso,Matrix.one_mul]; rfl
    | s => rw [scalar,occupied,s.2,← Matrix.mul_assoc,single_iso,Matrix.one_mul]; rfl
    | t => rw [scalar,occupied,t.2,← Matrix.mul_assoc,single_iso,Matrix.one_mul]; rfl
  · rw [occupied,pair,x.2,← Matrix.mul_assoc,show (occEmbed ⊗ₖ occEmbed)ᴴ *
      (occEmbed ⊗ₖ occEmbed) = 1 from pair_iso,Matrix.one_mul]

def step : NativeLetter W → CMatrix (Basis W) (Basis W)
 | .single g q => relocate (wireBasisEquiv (singleSplit q))
     (tensorOnSum (relocate unitBasisEquiv.symm (scalar g)) 1)
 | .cx p => relocate (wireBasisEquiv (pairSplit p.val.1 p.val.2 p.property))
     (tensorOnSum (relocate twoBasisEquiv.symm (occupied pair occProjCX 1)) 1)

theorem wired (g : NativeLetter W) : step g = g.matrix := by
  cases g with
  | single g q => rw [step,primitive.1]; rfl
  | cx p => rw [step,primitive.2]; rfl

def run : List (NativeLetter W) → CMatrix (Basis W) (Basis W)
 | [] => 1
 | g::gs => run gs * step g

theorem word (gs : List (NativeLetter W)) : run gs = nativeListMatrix gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [run,ih,wired]; rfl

def cost {W : Type} : NativeLetter W → ℝ
  | .single .h _ => price occProjH 1
  | .single .s _ => price occProjS (3/2)
  | .single .t _ => price occProjT (7/4)
  | .cx _ => price occProjCX 1

omit [Fintype W] [DecidableEq W] in
theorem local_cost (g : NativeLetter W) : 0 ≤ cost g ∧ cost g ≤ 2*π := by
  obtain ⟨a,b,c,d,e,f,g',h⟩ := prices
  rcases g with ⟨(_|_|_),q⟩|p
  · exact ⟨a,b⟩
  · exact ⟨c,d⟩
  · exact ⟨e,f⟩
  exact ⟨g',h⟩

#print axioms single_iso
#print axioms pair_iso
#print axioms primitive
#print axioms wired
#print axioms word
#print axioms local_cost
end SixBirdsBH.Closure.Approximate.ReceiverClock
