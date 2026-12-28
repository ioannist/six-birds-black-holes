import SixBirdsBH.Replica.Gravitational.JointRowEnergy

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

omit [Fintype C] in
theorem whole_power (V : Frames (Full A R)) (u : C) :
    whole j (Q u) V = power ((Q u)ᴴ *ᵥ fun k => (V v).valᴴ k (.inl j)) := by
  let X := (V v).val * Q u
  have he : ((Q u)ᴴ *ᵥ fun k => (V v).valᴴ k (.inl j)) =
      (fun i => (Xᴴ) i (.inl j)) := by
    funext i
    unfold X
    rw [conjTranspose_mul];rfl
  rw [he]
  apply Complex.ofReal_injective
  simp only [power,conjTranspose_apply,Complex.star_def,Complex.normSq_conj]
  rw [whole_cast,mass_diag,gram]
  simp only [X,gram,conjTranspose_mul,Matrix.mul_assoc]

theorem whole_bound (hQ : budget Q M) (V : Frames (Full A R)) :
    ∑ u, whole j (Q u) V ≤ M := by
  simp_rw [whole_power]
  have hb := hQ (fun k => (V v).valᴴ k (.inl j))
  rwa [energy,mul_one] at hb

omit [Fintype C] in
theorem total_nn (V : Frames (Full A R)) (u : C) :
    0 ≤ total j (Q u) V :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [Fintype C] in
theorem whole_nn (V : Frames (Full A R)) (u : C) :
    0 ≤ whole j (Q u) V :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [Fintype C] in
theorem loss_nn (V : Frames (Full A R)) (u : C) :
    0 ≤ loss j (Q u) V :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

#print axioms whole_power
#print axioms whole_bound
#print axioms total_nn
#print axioms whole_nn
#print axioms loss_nn
end SixBirdsBH.Replica.Gravitational.Joint
