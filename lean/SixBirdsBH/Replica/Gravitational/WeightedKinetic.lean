import SixBirdsBH.Replica.Gravitational.WeightedRates
import SixBirdsBH.Replica.Gravitational.BohrAveragedRows

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open BohrAveragedRows

theorem action (E : ListOf D) (B : Coupling D) (g Ω : ℝ) (f : ListOf D) (i : Fin D) :
    (bohrGeneratorMatrix E B g Ω *ᵥ f) i = bohrGeneratorAction E B g Ω f i := by
  let r := bohrSimpleTransitionRate E B g Ω i
  have hr : r i = 0 := by simp [r,bohrSimpleTransitionRate,emissionBath]
  have he (j) : (if j = i then 0 else r j) = r j := by
    split
    · subst j; exact hr.symm
    · rfl
  have ht (j) : bohrGeneratorMatrix E B g Ω i j * f j =
      r j * f j - (if i = j then (∑ k, r k) * f i else 0) := by
    change (if i = j then -(∑ k, if k = i then 0 else r k) else r j) * f j = _
    simp_rw [he]
    split
    · subst j; simp [hr]
    · simp
  rw [Matrix.mulVec,dotProduct]
  simp_rw [ht,Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _),Finset.sum_mul,← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  rfl

variable (h : 0 < l) (ha : 0 < a) (g Φ : ℝ) (hΩ : 0 < Ω)

def X (l a Φ : ℝ) (d : ℕ) (w : Sample) := energy l a (unitCost Φ l) (readRaw d w)
def O (R : Reference D) (w : Sample) := selectedBohrCoupling (canonicalHeatQ l) (Bp h ha R w)

theorem exact_generator (f : SingleTest l) (R : Reference D) (w : Sample) (i : Fin D) :
    weighted (Bp h ha R w) (fun j => squareGrid h (generatorTest g Φ hΩ f) (level l a D w) (i,j)) i =
      (bohrGeneratorMatrix (X l a Φ D w) (O h ha R w) g Ω *ᵥ (fun j => f (live h a D w j))) i := by
  rw [action,generatorTest,marked]
  rfl

def discrepancy (Ω : ℝ) (Lq : Acting l) (f : SingleTest l) (R : Reference D) (w : Sample) :=
  ‖gridRead (live h a D w) (Lq f) - physicalGenerator (X l a Φ D w)
      (O h ha R w) g Ω (gridRead (live h a D w) f)‖ ^ 2

theorem discrepancy_eq (Lq : Acting l) (f : SingleTest l) (R : Reference D) (w : Sample) :
    discrepancy h ha g Φ Ω Lq f R w =
      actualSq h ha (generatorTest g Φ hΩ f) (Lq f) R w := by
  rw [discrepancy,grid_defect_sq,actualSq,squaredAverage]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [residual,exact_generator,sub_sq_comm]
  rfl

/-- Fixed reference convergence on the requested subsequence only. -/
def DeterministicRows (R : ∀ d, Reference d) (n : ℕ → ℕ) :=
  ∀ (u : SquareTest l) (v : SingleTest l), Represents u v →
    Tendsto (fun j => detSq h u v (R (n j))) atTop (𝓝 0)

include hΩ in
/-- KIN (12) in the norm consumed by the finite-orbit comparison. -/
theorem rate_limit (bey : BeyTheorem24) (R : ∀ d, Reference d) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hr : DeterministicRows h R n)
    {Lq : Acting l} (hl : IsNative l g Φ Ω Lq) (f : SingleTest l) :
    (∀ d, 2 ≤ d → Integrable (discrepancy h ha g Φ Ω Lq f (R d)) (law h ha d)) ∧
    Tendsto (fun j => ∫ w, discrepancy h ha g Φ Ω Lq f (R (n j)) w ∂law h ha (n j))
      atTop (𝓝 0) := by
  have ee (d) : discrepancy h ha g Φ Ω Lq f (R d) =
      actualSq h ha (generatorTest g Φ hΩ f) (Lq f) (R d) :=
    funext (discrepancy_eq h ha g Φ hΩ Lq f (R d))
  simp_rw [ee]
  exact ⟨fun d hd => (ordinary h ha _ _ bey R hd).1,
    averaged h ha _ _ bey R hn (hr _ _ (represented g Φ hΩ hl f))⟩

#print axioms action
#print axioms exact_generator
#print axioms discrepancy_eq
#print axioms rate_limit
end SixBirdsBH.Replica.Gravitational.SourceLimit
