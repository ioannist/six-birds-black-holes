import SixBirdsBH.Replica.Gravitational.WallRampAdjoint

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

variable {r M L : ℝ} {ψ : ℝ → ℝ}

variable {x x' y y' : ℝ} {F G : ℝ → ℝ → ℝ} {A B : ℝ}

def shared (X : Fin D → ℝ) (F G : ℝ → ℝ → ℝ) :=
  sample X (fun x => insideRow X F x * insideRow X G x)

def center (F G : ℝ → ℝ → ℝ) (x : ℝ) := traceRow hl F x * traceRow hl G x
def target (F G : ℝ → ℝ → ℝ) := ∫ x, center hl F G x ∂prob hl
def prime (F G : ℝ → ℝ → ℝ) (x : ℝ) := center hl F G x +
  adjointRow hl F (traceRow hl G) x + adjointRow hl G (traceRow hl F) x

def crossTerm (X : Fin D → ℝ) (F G : ℝ → ℝ → ℝ) :=
  delta hl X (fun x => pert hl X F x * traceRow hl G x)
def leftover (X : Fin D → ℝ) (F G : ℝ → ℝ → ℝ) :=
  crossTerm hl X F G + crossTerm hl X G F +
    sample X (fun x => pert hl X F x * pert hl X G x)

theorem sample_add (X : Fin D → ℝ) (f g : ℝ → ℝ) :
    sample X (fun x => f x + g x) = sample X f + sample X g := by
  rw [sample,Finset.sum_add_distrib,mul_add];rfl

theorem delta_add (X : Fin D → ℝ) (hf : Continuous f) (hg : Continuous g) :
    delta hl X (fun x => f x + g x) = delta hl X f + delta hl X g := by
  rw [delta,sample_add,integral_add ((on_q hl).int hf) ((on_q hl).int hg),delta,delta]
  ring

theorem four_terms (X : Fin D → ℝ) (F G : ℝ → ℝ → ℝ) :
    shared X F G =
      sample X (center hl F G) +
      sample X (fun x => pert hl X F x * traceRow hl G x) +
      sample X (fun x => pert hl X G x * traceRow hl F x) +
      sample X (fun x => pert hl X F x * pert hl X G x) := by
  rw [←sample_add,←sample_add,←sample_add,shared]
  congr 1
  funext x
  simp only [insideRow,center,traceRow,pert,delta,prob]
  ring

#print axioms shared
#print axioms center
#print axioms target
#print axioms prime
#print axioms crossTerm
#print axioms leftover
#print axioms sample_add
#print axioms delta_add
#print axioms four_terms
end SixBirdsBH.Replica.Gravitational.WallInverse
