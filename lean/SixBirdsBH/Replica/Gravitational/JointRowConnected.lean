import SixBirdsBH.Replica.Gravitational.JointRowEqual

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Joint
open Matrix Filter MeasureTheory MeasureTheory.Measure SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
set_option maxHeartbeats 650000


local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsHaarMeasure (frameHaar (I := I)) := by unfold frameHaar; infer_instance

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {C : Type*} [Fintype C]
variable {E A R : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
  [∀ u, Fintype (A u)] [∀ u, DecidableEq (A u)]
  [∀ u, Fintype (R u)] [∀ u, DecidableEq (R u)]
variable {u v w : C}

variable (j : A v) (Q : ∀ u, Matrix (Full A R v) (Full A R u) ℂ)
variable {M D : ℝ}

variable (F : ∀ u w, R u → R w → ℝ)
variable {r b : ℝ}

def connected (D : ℝ) (u w : C) :=
  let n := size (Full A R v)
  let a := size (Full A R u)
  let b := size (Full A R w)
  ((∑ i, ∑ k, F u w i k) / (a*b)) *
    ((cross (Q u) (Q w) - a*n*b/D^2) / (n*(n+1)))

variable {j Q} (h : Calibrated j Q D M)
include h
theorem Calibrated.exact (hu : u ≠ v) (hw : w ≠ v) (hne : u ≠ w) :
    tagged j Q F D u w = connected Q F D u w := by
  have he (t : C) (ht : t ≠ v) : size (Full A R t) = size (R t) := by
    rw [h.counts,h.outside ht,zero_add]
  have hz (t : C) (ht : t ≠ v) (V : Frames (Full A R)) :
      total j (Q t) V = whole j (Q t) V := by
    rw [split,h.off ht,zero_add]
  rw [connected]
  rw [he _ hu,he _ hw,div_eq_mul_inv (∑ i, ∑ k, F u w i k),Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [separate j (Q u) (Q w) i k hne]
  simp_rw [hz u hu,hz w hw]
  rw [whole_pair,h.match_mass,h.match_mass,he _ hu,he _ hw,h.outside hu,h.outside hw]
  haveI : Nonempty (R u) := ⟨i⟩
  haveI : Nonempty (R w) := ⟨k⟩
  have ha : 0 < size (R u) := by unfold size;positivity
  have hb : 0 < size (R w) := by unfold size;positivity
  have hn := h.npos
  have hd := h.positive
  field_simp
  ring

#print axioms connected
#print axioms Calibrated.exact
end SixBirdsBH.Replica.Gravitational.Joint
