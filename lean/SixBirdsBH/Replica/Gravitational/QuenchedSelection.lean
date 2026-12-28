import SixBirdsBH.Replica.Gravitational.QuenchedWitness
import SixBirdsBH.Replica.Gravitational.ThermalUVReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


open MarkedLimit BohrBeyRigidity

/-- Selection precedes the choice of bath, initial state and clock.
The independent hard draw and the two centered edits occur later. -/
structure Laboratory (l : ℝ) where
  N : ℕ → ℕ
  p : ℕ → ℕ
  size : Sizes N p l
  G : ∀ i, Amplitudes (N i) (p i)
  support : ∀ i U, IsOpen U → G i ∈ U → 0 < gaussian (N i) (p i) U
  frozen : Frozen N p (mixed l) (fun i c => Fermion.raw (N i) (degree (p i) c) (G i c))

def select (hl : 0 < l) {N p : ℕ → ℕ} (s : Sizes N p l) : Laboratory l :=
  ⟨N,p,s,(fixed_raw hl s).choose,(fixed_raw hl s).choose_spec.1,(fixed_raw hl s).choose_spec.2⟩

def original (hl : 0 < l) : Laboratory l := select hl (sizes hl)

variable (s : Setup) (L : Laboratory s.l)

def assign : Setup :=
  { s with R := whole L.frozen, n := fun i => dim (L.N i),
           hn := (increasing L.size).tendsto_atTop }

theorem dimensions (i : ℕ) : (assign s L).n i = 2^(L.N i) := dimension _

theorem actual (i : ℕ) : (assign s L).R ((assign s L).n i) = slot L.frozen i :=
  physical L.size L.frozen i

theorem grid (i : ℕ) : Monotone (oldGrid s.l (assign s L).R ((assign s L).n i)) :=
  ordered L.size L.frozen i

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [StarRing B] [StarModule ℝ B]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (V : Vacuum s.l B) {A : Actions s.l E}

theorem source (hv : Represents V A) :
    SourceWords s.h (assign s L).R (assign s L).n A.mass :=
  words s.h L.frozen V L.size hv

#print axioms select
#print axioms original
#print axioms assign
#print axioms dimensions
#print axioms actual
#print axioms grid
#print axioms source
end SixBirdsBH.Replica.Gravitational.Quenched
