import SixBirdsBH.Replica.Gravitational.JointRowDownward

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

variable [DecidableEq C] {D M : ℝ} {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ}

variable {d B Ω : ℝ} {χ ψ : ℝ → ℝ}
variable {e : ∀ u, E u → ℝ} {G : ∀ v, E v → ∀ u w, E u → E w → ℝ}

variable (F : ∀ v, E v → ∀ u w, E u → E w → ℝ)

/-- The diagonal cost has at most one unit per possible cell.
This includes empty fibres. -/
theorem sum_scaleCost (h : Core Q D M) {a b : ℝ} (hb : 0 ≤ b) :
    ∑ v, ∑ _j : E v, (a/D + b/size (E v)) ≤ a + size C*b := by
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change ∑ v, size (E v)*(a/D) + ∑ v, size (E v)*(b/size (E v)) ≤ _
  rw [←Finset.sum_mul,h.dimension,mul_div_cancel₀ _ h.positive.ne']
  refine add_le_add le_rfl ?_
  have hi (v : C) : size (E v) * (b/size (E v)) ≤ b := by
    by_cases hn : size (E v) = 0
    · simpa [hn] using hb
    · exact le_of_eq (mul_div_cancel₀ _ hn)
  exact (Finset.sum_le_sum (fun v _ => hi v)).trans_eq (by simp [size])

def scaleCost (M B Ω d K : ℝ) := (1+M)*B * (6*(d/Ω)+4*K*(d/Ω)^2)

theorem Core.coefficient_scaleCost (h : Core Q D M) (a : Window e G Ω d B χ ψ) :
    let F := filterWeight e G Ω χ ψ
    ∑ v, ∑ j : E v, ∑ u, ∑ w, |correction j (F v j) Q D u w -
      principal (F v j) Q D v u w| ≤ scaleCost M B Ω d (size C) := by
  have hm := (sq_nonneg _).trans h.norm
  have hb := a.nn
  exact (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun j _ =>
    h.pay_weights a v j).trans ((sum_scaleCost h (b := 4*(1+M)*(B*(d/Ω)^2))
      (by positivity)).trans_eq (by unfold scaleCost;ring))

#print axioms sum_scaleCost
#print axioms scaleCost
#print axioms Core.coefficient_scaleCost
end SixBirdsBH.Replica.Gravitational.Joint
