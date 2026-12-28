import SixBirdsBH.Replica.Gravitational.TwinRecordFrame

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.TwinRecord
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open SoftClock HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}

open Real

def stub (β lo hi : ℝ) (E : ListOf D) (i : Fin D) :=
  if E i ∈ Icc lo hi then exp (-(β*E i)) else 0

def massAt (β lo hi : ℝ) (E : ListOf D) := ∑ i, stub β lo hi E i

def thermal (β lo hi : ℝ) (E : ListOf D) (i : Fin D) :=
  stub β lo hi E i / massAt β lo hi E

def views (q g Ω β lo hi δ : ℝ) {n : ℕ} (f : (Fin n → Option ℝ) → ℝ)
    (E : ListOf D) (B : Coupling D) :=
  bohrQuantumRecordExpectation E (selectedBohrCoupling q B) g Ω δ (thermal β lo hi E) n f

def error (q Φ g Ω β lo hi δ : ℝ) {n : ℕ} (f : (Fin n → Option ℝ) → ℝ) (x : Frame D) :=
  let v := views (D := D) q g Ω β lo hi δ f
  |v (darkBohrEnergy x.E) (darkBohrCoupling x.B) - v x.E x.B| +
  |v (plusBohrEnergy x.E Φ x.ξ) (plusBohrCoupling x.B) - v x.E x.B|

def floorMass (h : 0 < l) (C β lo hi : ℝ) :=
  ∫ x, (Icc lo hi).indicator (fun t => exp (-(β * max t 0))) x
    ∂(bohrEquilibriumEnergyLaw h C : Measure ℝ)

theorem mass_pos (h : 0 < l) (hm : 0 < (bohrEquilibriumEnergyLaw h C : Measure ℝ) (Icc lo hi))
    (β : ℝ) : 0 < floorMass h C β lo hi := by
  let f (t : ℝ) := exp (-(β * max t 0))
  have hf : Continuous f := by unfold f; fun_prop
  have hp : ∀ t, 0 ≤ (Icc lo hi).indicator f t := indicator_nonneg fun _ _ => (exp_pos _).le
  have hs : Function.support ((Icc lo hi).indicator f) = Icc lo hi := by
    ext x
    by_cases hx : x ∈ Icc lo hi <;> simp [hx,f]
  have hi' : IntegrableOn f (Icc lo hi) (bohrEquilibriumEnergyLaw h C : Measure ℝ) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  change 0 < ∫ t, (Icc lo hi).indicator f t ∂(bohrEquilibriumEnergyLaw h C : Measure ℝ)
  rw [integral_pos_iff_support_of_nonneg hp (hi'.integrable_indicator measurableSet_Icc),hs]
  exact hm

def Floors (Φ β lo hi c : ℝ) (x : Frame D) :=
  c * D ≤ massAt β lo hi x.E ∧
  c * D ≤ massAt β lo hi (darkBohrEnergy x.E) ∧
  c * D ≤ massAt β lo hi (plusBohrEnergy x.E Φ x.ξ)

def Crossing (lo hi Φ : ℝ) (x : Frame D) :=
  ((Finset.univ.filter (fun i : Fin D =>
    (plusBohrEnergy x.E Φ x.ξ i ∈ Icc lo hi ↔ darkBohrEnergy x.E i ∉ Icc lo hi))).card : ℝ) / D

#print axioms mass_pos
end SixBirdsBH.Replica.Gravitational.TwinRecord
