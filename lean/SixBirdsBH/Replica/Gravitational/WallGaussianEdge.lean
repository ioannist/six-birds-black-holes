import SixBirdsBH.Replica.Gravitational.WallGaussianConnected

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open Joint Matrix SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar

variable {C : Type*} [Fintype C]
variable {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
variable [DecidableEq C] {D M : ℝ} {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ}
variable {d B Ω : ℝ} {χ ψ : ℝ → ℝ}
variable {e : ∀ u, E u → ℝ} {G F : ∀ v, E v → ∀ u w, E u → E w → ℝ}
variable (hq : Core Q D M)

open scoped NNReal
variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ] {r : ℝ}

structure Edge (μ : Measure W) (D r : ℝ) where
  wind : ℝ
  polynomial : ℝ
  variance : ℝ≥0
  field : W → ℝ
  spec : PairMarginal μ D r wind polynomial variance field

namespace Edge
variable (a b : Edge μ D r)

def factor := squareField D a.wind a.polynomial a.variance a.field
def pair (s : W) := a.factor s * b.factor s
def average := ∫ s, a.pair b s ∂μ
def affine := 1+2*a.wind+2*b.wind

theorem pair_int : Integrable (a.pair b) μ := (a.spec.double_mean b.spec).1
theorem error : |a.average b - a.affine b| ≤ 8700*r^2 := (a.spec.double_mean b.spec).2

theorem close : |a.average b - 1| ≤ 8704*r := by
  have t := abs_le.mp (a.error b)
  have h := abs_le.mp a.spec.wind
  have k := abs_le.mp b.spec.wind
  have hr : r^2 ≤ r := by nlinarith [a.spec.nn,a.spec.small]
  unfold affine at t
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem bounded : |a.average b| ≤ 8705 := by
  have t := abs_le.mp (a.close b)
  exact abs_le.mpr ⟨by linarith [a.spec.small], by linarith [a.spec.small]⟩

end Edge

abbrev Panel (E : C → Type*) (μ : Measure W) (D r : ℝ) :=
  ∀ u v, E u → E v → Edge μ D r

variable (A : Panel E μ D r) (G : ∀ v, E v → ∀ u w, E u → E w → ℝ)

def multiplyPair (P : Edge μ D r → Edge μ D r → ℝ)
    (v : C) (j : E v) (u w : C) (i : E u) (k : E w) :=
  G v j u w i k * P (A u v i j) (A v w j k)

def observedPair (s : W) := multiplyPair A G (fun a b => a.pair b s)
def averagedPair := multiplyPair A G Edge.average
def linearPair := multiplyPair A G Edge.affine

#print axioms Edge.factor
#print axioms Edge.pair
#print axioms Edge.average
#print axioms Edge.affine
#print axioms Edge.pair_int
#print axioms Edge.error
#print axioms Edge.close
#print axioms Edge.bounded
#print axioms multiplyPair
#print axioms observedPair
#print axioms averagedPair
#print axioms linearPair
end SixBirdsBH.Replica.Gravitational.WallInverse
