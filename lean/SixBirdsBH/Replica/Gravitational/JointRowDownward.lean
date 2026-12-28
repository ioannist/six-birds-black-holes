import SixBirdsBH.Replica.Gravitational.JointRowPrincipal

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

/-- Frequency filters need no lower cut at this stage. G is the entire
remaining conditional weight and may couple all three slots. -/
structure Window (e : ∀ u, E u → ℝ) (G : ∀ v, E v → ∀ u w, E u → E w → ℝ)
    (Ω d B : ℝ) (χ ψ : ℝ → ℝ) : Prop where
  positive : 0 < Ω
  diam : 0 ≤ d
  nn : 0 ≤ B
  first : ∀ x, |χ x| ≤ 1
  second : ∀ x, |ψ x| ≤ 1
  mesh : ∀ u i k, e u i - e u k ≤ d
  weight : ∀ v j u w i k, |G v j u w i k| ≤ B

abbrev filterWeight (e : ∀ u, E u → ℝ) (G : ∀ v, E v → ∀ u w, E u → E w → ℝ)
    (Ω : ℝ) (χ ψ : ℝ → ℝ) (v : C) (j : E v) :=
  physical e (e v j) (G v j) Ω χ ψ

omit [Fintype C] [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] [DecidableEq C] in
theorem off_slot (j : E v) (u w : C) (i : E u) (k : E w)
    (he : Sigma.mk u i = Sigma.mk v j ∨ Sigma.mk w k = Sigma.mk v j) :
    filterWeight e G Ω χ ψ v j u w i k = 0 := by
  let a (p : Σ u, E u) := e p.1 p.2
  unfold filterWeight physical
  rcases he with hi|hk
  · have eq : e u i = e v j := congrArg a hi
    rw [eq,none (by simp : e v j-e v j ≤ 0),zero_mul,mul_zero]
  · have eq : e w k = e v j := congrArg a hk
    rw [eq,none (by simp : e v j-e v j ≤ 0),mul_zero,mul_zero]

omit [Fintype C] [∀ u, Fintype (E u)] in
theorem Window.localize (a : Window e G Ω d B χ ψ) (j : E v) :
    Small v (cut j (filterWeight e G Ω χ ψ v j)) (B*(d/Ω)) (B*(d/Ω)^2) := by
  let x (u : C) (i : Others ⟨v,j⟩ u) := e u i.val
  exact physical_small x (e v j) (cut j (G v j)) a.nn a.diam a.positive a.first a.second
    (fun u i k => a.mesh u i.val k.val)
    (fun i => abs_sub_le_iff.mpr ⟨a.mesh v i.val j,a.mesh v j i.val⟩)
    (fun u w i k => a.weight v j u w i.val k.val)

theorem Core.pay_weights (h : Core Q D M) (a : Window e G Ω d B χ ψ) (v : C) (j : E v) :
    let F := filterWeight e G Ω χ ψ v j
    ∑ u, ∑ w, |correction j F Q D u w - principal F Q D v u w| ≤
      6 * (1+M) * (B*(d/Ω))/D + 4*(1+M)*(B*(d/Ω)^2)/size (E v) :=
  h.pay j _ (off_slot j) (a.localize j)

#print axioms filterWeight
#print axioms off_slot
#print axioms Window.localize
#print axioms Core.pay_weights
end SixBirdsBH.Replica.Gravitational.Joint
