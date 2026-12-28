import SixBirdsBH.Replica.Gravitational.QuenchedCalculus

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


open scoped ENNReal
attribute [local instance] nonzero_dim
variable {N p : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)}
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
variable [StarRing B]
variable (hl : 0 < l) (H : Frozen N p (mixed l) F) (V : Vacuum l B)

def encode : Probe l → Pairing N B
  | .scalar f => together hl H V f
  | .field => gen hl H V 1
  | .times x y => encode x * encode y
  | .minus x y => encode x - encode y
  | .scale c x => c • encode x
  | .adj x => star (encode x)

theorem first (x : Probe l) (j : ℕ) :
    (encode hl H V x).1 j = x.eval hl (slot H j) := by
  induction x with
  | scalar f => rfl
  | field => rfl
  | times x y hx hy =>
    rw [Probe.eval,← hx,← hy]; rfl
  | minus x y hx hy =>
    rw [Probe.eval,← hx,← hy]; rfl
  | scale c x hx =>
    rw [Probe.eval,← hx]
    change c • (encode hl H V x).1 j = _
    ext i k
    simp [Matrix.smul_apply,Complex.real_smul]
  | adj x hx => rw [Probe.eval,← hx];rfl

theorem second (x : Probe l) :
    (encode hl H V x).2 = V.apply x := by
  induction x with
  | scalar f => rfl
  | field => rfl
  | times x y hx hy => rw [Vacuum.apply,← hx,← hy];rfl
  | minus x y hx hy => rw [Vacuum.apply,← hx,← hy];rfl
  | scale c x hx => rw [Vacuum.apply,← hx];rfl
  | adj x hx => rw [Vacuum.apply,← hx];rfl

#print axioms encode
#print axioms first
#print axioms second
end SixBirdsBH.Replica.Gravitational.Quenched
