import SixBirdsBH.Replica.Gravitational.BohrClockCoupling
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.DarkKernel
open Matrix Finset
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 360000

variable {I : Type*} [Fintype I] (E : I → ℝ) (B : Matrix I I ℂ)

/-- Rows labelled by one collective frequency and one output coordinate. -/
def stack (g Ω : ℝ) : Matrix (EmissionFrequency E × I) I ℂ :=
  fun p i => bohrEmissionOperator E B g Ω p.1 p.2 i

theorem stacked (g Ω : ℝ) :
    bohrEmissionRate E B g Ω = (stack E B g Ω)ᴴ * stack E B g Ω := by
  ext i j
  simp only [bohrEmissionRate,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
    Fintype.sum_prod_type,stack]

theorem collective (g Ω : ℝ) (x : I → ℂ) :
    bohrEmissionRate E B g Ω *ᵥ x = 0 ↔
      ∀ ω : EmissionFrequency E, bohrEmissionOperator E B g Ω ω *ᵥ x = 0 := by
  rw [stacked,Matrix.conjTranspose_mul_self_mulVec_eq_zero]
  constructor
  · intro hm ω
    exact funext fun j => congrFun hm (ω,j)
  · intro hm
    exact funext fun p => congrFun (hm p.1) p.2

abbrev Levels := ↥(Finset.univ.image E)

def atLevel (i : I) : Levels E := ⟨E i, Finset.mem_image_of_mem E (Finset.mem_univ _)⟩

abbrev Fiber (e : Levels E) := {i : I // E i = e.val}

def restrictTo (e : Levels E) (x : I → ℂ) (i : Fiber E e) := x i.val

def lower (e : Levels E) : Matrix I (Fiber E e) ℂ :=
  fun j i => if E j < e.val then B j i.val else 0

def factor (q g Ω ω : ℝ) : ℂ :=
  (g * Real.sqrt (emissionBath Ω ω) : ℝ) * (selectedBohrCouplingScale q : ℂ)

theorem factor_ne {q g Ω ω : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hg : 0 < g) (hΩ : 0 < Ω) (hω : 0 < ω) : factor q g Ω ω ≠ 0 := by
  have ha : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hq')
  have hb : 0 < 1-q := sub_pos.mpr hq'
  have hc : 0 < emissionBath Ω ω := by
    rw [emissionBath,max_eq_left hω.le]
    positivity
  have hu : 0 < selectedBohrCouplingScale q := by unfold selectedBohrCouplingScale; positivity
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.ofReal_ne_zero.mpr hu.ne')

theorem row (q g Ω : ℝ) (x : I → ℂ) (e : Levels E) (j : I) (ω : EmissionFrequency E)
    (he : e.val - E j = ω.val) :
    (bohrEmissionOperator E (selectedBohrCoupling q B) g Ω ω *ᵥ x) j =
      factor q g Ω ω.val * (lower E B e *ᵥ restrictTo E e x) j := by
  have hp := (mem_emission_frequencies.mp ω.property).1
  have hj : E j < e.val := by linarith
  rw [Matrix.mulVec,dotProduct,Matrix.mulVec,dotProduct,Finset.mul_sum]
  refine Finset.sum_congr_set {i | E i = e.val} _ _ ?_ ?_
  · intro i hi
    have hu : E i - E j = ω.val := by rw [show E i = e.val from hi,he]
    simp only [bohrEmissionOperator,hu,if_true,selectedBohrCoupling,Matrix.smul_apply,
      smul_eq_mul,factor,lower,hj,restrictTo]
    ring
  · intro i hi
    have hn : E i - E j ≠ ω.val := fun h => hi (show E i = e.val by linarith)
    simp [bohrEmissionOperator,hn]

#print axioms stacked
#print axioms collective
#print axioms factor_ne
#print axioms row
end SixBirdsBH.Replica.Gravitational.DarkKernel
