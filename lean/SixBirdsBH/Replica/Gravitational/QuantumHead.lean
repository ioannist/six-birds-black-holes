import SixBirdsBH.Replica.Gravitational.QuantumVacuum

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
namespace Inner
variable (E : ListOf D) (B : Coupling D) (g Ω : ℝ) (i : Fin D) (T : ℝ) (W : Writer H) (f : C(H,ℝ))

abbrev Prefix (H : Type*) (D : ℕ) := ℝ × H × Coupling D
abbrev Value (H : Type*) [MetricSpace H] (D : ℕ) := C(Prefix H D,ℝ)

def still : Value H D := by
  refine ⟨fun p => ∑ j : Fin D, Complex.normSq ((V E B g Ω p.1 * p.2.2) j i) * f p.2.1, ?_⟩
  have hc := V_cont E B g Ω
  have hv : Continuous (fun p : Prefix H D => V E B g Ω p.1 * p.2.2) := by fun_prop
  refine continuous_finset_sum _ fun j _ => Continuous.mul ?_ (by fun_prop)
  exact Complex.continuous_normSq.comp ((continuous_apply i).comp ((continuous_apply j).comp hv))

def integrand (k : ℕ) (u : Value H D) (p : Prefix H D) (s : ℝ) :=
  ∑ ω : EmissionFrequency E, u (s,W k (T-s,ω.val,p.2.1),
    bohrEmissionOperator E B g Ω ω * (V E B g Ω (p.1-s) * p.2.2))

omit [CompactSpace H] in
theorem integrand_cont (k : ℕ) (u : Value H D) :
    Continuous (Function.uncurry (integrand E B g Ω T W k u)) := by
  have hv := V_cont E B g Ω
  unfold Function.uncurry integrand
  refine continuous_finset_sum _ fun ω _ => ?_
  fun_prop

def evolve (k : ℕ) (u : Value H D) : Value H D :=
  ⟨fun p => ∫ s in 0..p.1, integrand E B g Ω T W k u p s,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := integrand E B g Ω T W k u)
      (integrand_cont E B g Ω T W k u) continuous_fst⟩

def exactCount : ℕ → Value H D
  | 0 => still E B g Ω i f
  | k+1 => evolve E B g Ω T W k (exactCount k)

theorem read_next (k : ℕ) (p : Prefix H D) :
    exactCount E B g Ω i T W f (k+1) p =
      ∫ s in 0..p.1, integrand E B g Ω T W k (exactCount E B g Ω i T W f k) p s := by
  rw [exactCount]
  rfl
end Inner

#print axioms Inner.integrand_cont
#print axioms Inner.read_next
end SixBirdsBH.Replica.Gravitational.MarkedLimit
