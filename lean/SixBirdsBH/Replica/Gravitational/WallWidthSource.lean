import SixBirdsBH.Replica.Gravitational.WallWidthAverage

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
variable {lam b₀ B R x y z S K A L m a c t J : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} {X Y : Fin d → ℝ}

open Joint Matrix SoftClock SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator
local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
variable {C : Type*} [Fintype C] [DecidableEq C] {j : ℕ} {M : ℝ}
variable (p : Tags) (P : ℕ → ℝ → ℝ → ℝ) (X Y : Fin d → ℝ)
variable (s : Fin d → C) (Q : Matrix (Fin d) (Fin d) ℂ)

abbrev FibreOf (s : Fin d → C) (k : C) := {i : Fin d // s i = k}
abbrev rankEquiv (s : Fin d → C) : (Σ k, FibreOf s k) ≃ Fin d := Equiv.sigmaFiberEquiv s

def asBlocks := Q.submatrix (rankEquiv s) (rankEquiv s)

def chartCore (j : ℕ) (M : ℝ) :=
  Aligned (rankEquiv s) j ∧ Core (asBlocks s Q) d M

def placedSquare (i j : Fin d) (z : Fin d × Fin d → ℝ) :=
  squareField d (wind lam (sourceImage lam b₀) X (Y i) (Y j)) (P (pairHead d) (Y i) (Y j))
    (sampleVariance hl h₀ (nativeLocations Y) (i,j))
    (fun z => sampleField hl h₀ (nativeLocations Y) z (i,j)) z

def placedSingle (z : (Fin d × Fin d → ℝ) × Frames (FibreOf s)) :=
  ∑ u, ∑ v, ∑ i : FibreOf s u, ∑ j : FibreOf s v,
    (chartSingle Y p (rankEquiv s) lam u v i j *
      placedSquare hl h₀ P X Y i.1 j.1 z.1) * intensity (asBlocks s Q) i j z.2

def placedBare (z : Fin d × Fin d → ℝ)
    (v : C) (j : FibreOf s v) (u w : C) (i : FibreOf s u) (k : FibreOf s w) :=
  chartBare Y p (rankEquiv s) lam v j u w i k *
    (placedSquare hl h₀ P X Y i.1 j.1 z * placedSquare hl h₀ P X Y j.1 k.1 z)

def placedDouble (z : (Fin d × Fin d → ℝ) × Frames (FibreOf s)) :=
  Joint.twice (filterWeight (chartEnergy Y p (rankEquiv s) lam)
    (placedBare hl h₀ p P X Y s z.1) p.Ω (fun _ => 1) (fun _ => 1)) (asBlocks s Q) z.2

def rateA := ∫ z, placedSingle hl h₀ p P X Y s Q z / (d:ℝ)
  ∂(iid (Fin d × Fin d)).prod (joint (FibreOf s))
def rateQ := ∫ z, placedDouble hl h₀ p P X Y s Q z / (d:ℝ)
  ∂(iid (Fin d × Fin d)).prod (joint (FibreOf s))
def rateC (lam : ℝ) := weightedTrace Y p (rankEquiv s) (asBlocks s Q) lam

#print axioms FibreOf
#print axioms rankEquiv
#print axioms asBlocks
#print axioms chartCore
#print axioms placedSquare
#print axioms placedSingle
#print axioms placedBare
#print axioms placedDouble
#print axioms rateA
#print axioms rateQ
#print axioms rateC
end SixBirdsBH.Replica.Gravitational.WallInverse
