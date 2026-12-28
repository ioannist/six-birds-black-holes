import SixBirdsBH.Replica.Gravitational.JointRowOrbit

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

variable (j : A v) (Q : Matrix (Full A R v) (Full A R u) ℂ)
  (P : Matrix (Full A R v) (Full A R w) ℂ)

theorem single (i : R u) :
    (∫ V, entry j Q i V ∂joint (Full A R)) =
      (∫ V, total j Q V ∂joint (Full A R)) / size (R u) := by
  rw [average (entry_cont j Q i),←integral_div]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [spin_entry]
  exact (projected (E := R) (u := u) (beam_cont (vec j Q V) i)).trans (one _ _)

theorem repeated (i k : R u) (hne : i ≠ k) :
    (∫ V, entry j Q i V * entry j Q k V ∂joint (Full A R)) =
      (∫ V, total j Q V * total j Q V ∂joint (Full A R)) /
        (size (R u) * (size (R u) + 1)) := by
  have hc : Continuous (fun V => entry j Q i V * entry j Q k V) :=
    (entry_cont j Q i).mul (entry_cont j Q k)
  rw [average hc,←integral_div]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [spin_entry]
  exact (projected (E := R) (u := u) ((beam_cont (vec j Q V) i).mul
    (beam_cont (vec j Q V) k))).trans (two _ i k hne)

theorem separate (i : R u) (k : R w) (hne : u ≠ w) :
    (∫ V, entry j Q i V * entry j P k V ∂joint (Full A R)) =
      (∫ V, total j Q V * total j P V ∂joint (Full A R)) /
        (size (R u) * size (R w)) := by
  have hc : Continuous (fun V => entry j Q i V * entry j P k V) :=
    (entry_cont j Q i).mul (entry_cont j P k)
  rw [average hc,←integral_div]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [spin_entry]
  rw [disjoint (E := R) hne (beam_cont (vec j Q V) i) (beam_cont (vec j P V) k),
    one,one,div_mul_div_comm]
  rfl

#print axioms single
#print axioms repeated
#print axioms separate
end SixBirdsBH.Replica.Gravitational.Joint
