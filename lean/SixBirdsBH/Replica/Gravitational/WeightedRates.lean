import SixBirdsBH.Replica.Gravitational.WeightedMeasure

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable (h : 0 < l) (ha : 0 < a) (g Φ : ℝ) (hΩ : 0 < Ω)

def Represents (u : SquareTest l) (v : SingleTest l) : Prop :=
  ∀ x : Cell l, v x = ∫ y, bohrMehlerKernel l x.val y.val * u (x,y) ∂bohrRawQProbabilityMeasure l

def energyAt (l Φ : ℝ) (x : Cell l) := bohrSpectralEnergy Φ l x.val
def strength (g l : ℝ) := g ^ 2 * selectedBohrCouplingScale (canonicalHeatQ l) ^ 2
def unitCost (Φ l : ℝ) := 1 / (2 * Φ * l ^ 2)

def test (u : SquareTest l) : SquareTest l := by
  have hb : Continuous (emissionBath Ω) := by
    unfold emissionBath
    exact (continuous_id.max continuous_const).div
      (continuous_const.add (continuous_id.max continuous_const))
      (fun w => (add_pos_of_pos_of_nonneg hΩ (le_max_right w 0)).ne')
  have he : Continuous (energyAt l Φ) := by unfold energyAt bohrSpectralEnergy; fun_prop
  exact ⟨fun p => strength g l * emissionBath Ω (energyAt l Φ p.1-energyAt l Φ p.2) * u p,
    (continuous_const.mul (hb.comp ((he.comp continuous_fst).sub
      (he.comp continuous_snd)))).mul u.continuous⟩

def generatorTest (f : SingleTest l) : SquareTest l :=
  test g Φ hΩ ⟨fun p => f p.2 - f p.1,(f.continuous.comp continuous_snd).sub
    (f.continuous.comp continuous_fst)⟩

theorem represented {Lq : Acting l} (hn : IsNative l g Φ Ω Lq) (f : SingleTest l) :
    Represents (generatorTest g Φ hΩ f) (Lq f) := by
  intro x
  rw [hn f x]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [bohrFixedQMehlerKernel,generatorTest,test,ContinuousMap.coe_mk,strength,energyAt,
    bohrSpectralEnergy]
  ring

def live (a : ℝ) (d : ℕ) (w : Sample) (i : Fin d) : Cell l := point h (level l a d w i)

theorem physical_value (w : Sample) (i : Fin D) :
    energyAt l Φ (live h a D w i) = energy l a (unitCost Φ l) (readRaw D w) i := by
  rw [energyAt,bohrSpectralEnergy,live,point_eq h (level_band h a D w),hard_coordinate h]
  unfold unitCost level
  ring

theorem marked (u : SquareTest l) (B : Coupling D) (w : Sample) (i : Fin D) :
    weighted B (fun j => squareGrid h (test g Φ hΩ u) (level l a D w) (i,j)) i =
      ∑ j, bohrSimpleTransitionRate (energy l a (unitCost Φ l) (readRaw D w))
        (selectedBohrCoupling (canonicalHeatQ l) B) g Ω i j *
          u (live h a D w i,live h a D w j) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖B j i‖ ^ 2 * (strength g l * emissionBath Ω
    (energyAt l Φ (live h a D w i) - energyAt l Φ (live h a D w j)) *
    u (live h a D w i,live h a D w j)) = _
  rw [physical_value,physical_value,bohrSimpleTransitionRate,selectedBohrCoupling,
    Matrix.smul_apply,smul_eq_mul,Complex.normSq_eq_norm_sq,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,strength]
  ring

#print axioms represented
#print axioms physical_value
#print axioms marked
end SixBirdsBH.Replica.Gravitational.SourceLimit
