import SixBirdsBH.Replica.Gravitational.JointRowTransport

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

variable (f : ∀ u, A u ≃ E u)

variable {D M : ℝ}

omit [DecidableEq I] [DecidableEq J] in
theorem power_change (e : J ≃ I) (x : I → ℂ) :
    power (fun i => x (e i)) = power x := e.sum_comp fun i => Complex.normSq (x i)

omit [∀ u, DecidableEq (E u)] [∀ u, DecidableEq (A u)] in
theorem budget_change {Q : ∀ u, Matrix (E v) (E u) ℂ} (h : budget Q M) :
    budget (rename f Q) M := by
  intro x
  let y (i : E v) := x ((f v).symm i)
  have he (u : C) : (rename f Q u)ᴴ *ᵥ x =
      fun k => ((Q u)ᴴ *ᵥ y) (f u k) := by
    ext k : 1
    have hh := (f v).sum_comp (fun i => (Q u)ᴴ (f u k) i * y i)
    simp only [y,Equiv.symm_apply_apply] at hh
    exact hh
  simp_rw [he,power_change]
  simpa only [y,power_change] using h y

def rows (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) (v u : C) :=
  Q.submatrix (Sigma.mk v) (Sigma.mk u)

variable [DecidableEq C]

theorem budget_rows {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (h : ‖Q‖^2 ≤ M) (v : C) :
    budget (rows Q v) M := by
  intro x
  let y (i : Σ u, E u) := (Pi.single v x : ∀ u, E u → ℂ) i.1 i.2
  have iy (i : E v) : y ⟨v,i⟩ = x i := by simp [y]
  have jy (u : C) (h : u ≠ v) (i : E u) : y ⟨u,i⟩ = 0 := by
    simp [y,Pi.single_eq_of_ne h]
  have hy : power y = power x := by
    unfold power
    rw [Fintype.sum_sigma,Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · simp [iy]
    · intro u _ hu
      simp [jy u hu]
  have hs (u : C) (k : E u) : (Qᴴ *ᵥ y) ⟨u,k⟩ = ((rows Q v u)ᴴ *ᵥ x) k := by
    rw [mulVec,dotProduct,Fintype.sum_sigma,Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · simp_rw [iy]
      rfl
    · intro w _ hw
      simp [jy w hw]
  have hh := power_estimate Qᴴ y
  rw [Matrix.l2_opNorm_conjTranspose,hy,power,Fintype.sum_sigma] at hh
  simp_rw [hs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right h
    (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))

#print axioms power_change
#print axioms budget_change
#print axioms rows
#print axioms budget_rows
end SixBirdsBH.Replica.Gravitational.Joint
