import SixBirdsBH.Recovery.ChannelOperator
import SixBirdsBH.Foundation.FiniteLaw

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Instruments
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

/-- The visible outcome and the hidden Kraus index are distinct. Completeness
is total, including outcomes that have zero probability on a chosen source. -/
structure Instrument (I O Ω K : Type*) [Fintype I] [DecidableEq I] [Fintype O]
    [Fintype Ω] [Fintype K] where
  op : Ω → K → CMatrix O I
  complete : ∑ ω,∑ k,(op ω k)ᴴ*op ω k=1

namespace Instrument
variable {I O Ω K : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype Ω] [DecidableEq Ω] [Fintype K]

def forget (M : Instrument I O Ω K) : KrausFamily I O (Ω × K) where
  op p := M.op p.1 p.2
  complete := by simpa only [Fintype.sum_prod_type] using M.complete

def branch (M : Instrument I O Ω K) (ω : Ω) (P : CMatrix I I) : CMatrix O O := krausMap (M.op ω) P

theorem branch_positive (M : Instrument I O Ω K) (ω : Ω) (ρ : Density I) :
    (M.branch ω ρ.matrix).PosSemidef := krausMap_positive _ _ ρ.positive

theorem branch_sum (M : Instrument I O Ω K) (P : CMatrix I I) :
    ∑ ω,M.branch ω P=krausMap M.forget.op P := by
  simp only [branch,forget,krausMap,Fintype.sum_prod_type]

def probability (M : Instrument I O Ω K) (ω : Ω) (ρ : Density I) : ℝ :=
  (Matrix.trace (M.branch ω ρ.matrix)).re

theorem probability_nonnegative (M : Instrument I O Ω K) (ω : Ω) (ρ : Density I) :
    0≤M.probability ω ρ := (Complex.le_def.mp (M.branch_positive ω ρ).trace_nonneg).1

theorem probability_sum (M : Instrument I O Ω K) (ρ : Density I) : ∑ ω,M.probability ω ρ=1 := by
  change (∑ ω,(Matrix.trace (M.branch ω ρ.matrix)).re)=1
  rw [← Complex.re_sum,← Matrix.trace_sum,M.branch_sum,
    trace_krausMap _ M.forget.complete,ρ.trace_one]
  rfl

theorem zero_probability_branch (M : Instrument I O Ω K) (ω : Ω) (ρ : Density I)
    (h : M.probability ω ρ=0) : M.branch ω ρ.matrix=0 := by
  apply (M.branch_positive ω ρ).trace_eq_zero_iff.mp
  apply Complex.ext
  · exact h
  · have hh := (Complex.le_def.mp (M.branch_positive ω ρ).trace_nonneg).2
    simpa using hh.symm

def outcomeLaw (M : Instrument I O Ω K) (ρ : Density I) : FiniteLaw Ω where
  mass ω := M.probability ω ρ
  nonneg ω := M.probability_nonnegative ω ρ
  total := M.probability_sum ρ

theorem probability_le_one (M : Instrument I O Ω K) (ω : Ω) (ρ : Density I) :
    M.probability ω ρ≤1 := by
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun ω => M.probability ω ρ)
    (fun ω _ => M.probability_nonnegative ω ρ) (Finset.mem_univ ω)
  rwa [M.probability_sum] at h

/-- The hidden-branch sum stays meaningful at zero probability: there is no
division by a source-dependent probability anywhere in this interface. -/
theorem branch_entry (M : Instrument I O Ω K) (ω : Ω) (P : CMatrix I I) (o p : O) :
    M.branch ω P o p=∑ k,∑ i,∑ j,M.op ω k o i*P i j*star (M.op ω k p j) := by
  simp only [branch,krausMap,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact Finset.sum_comm

end Instrument
end SixBirdsBH.Instruments
