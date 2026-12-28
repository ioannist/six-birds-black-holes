import SixBirdsBH.Replica.Gravitational.QuantumVacuum
import SixBirdsBH.Replica.Gravitational.QuantumScaled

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
open RecordKernel
namespace Inner
variable (E : ListOf D) (B : Coupling D) (g Ω : ℝ) (δ : ℝ) (i : Fin D)

def seq (u : BohrRadiation E m) : Coupling D :=
  fun j l => retainedEmissionSequence E B g Ω δ m (bohrRadiationChart E m (u,j)) l

def tape (u : BohrRadiation E m) : Tape m := fun j => (u j).map Subtype.val

def run (A : Coupling D) (b : Tape m → ℝ) : ℝ :=
  ∑ u : BohrRadiation E m, ∑ j : Fin D,
    Complex.normSq ((seq E B g Ω δ u * A) j i) * b (tape E u)

theorem identity (b : Tape m → ℝ) :
    run E B g Ω δ i 1 b =
      bohrQuantumRecordExpectation E B g Ω δ (pureAt i) m b := by
  simp [run,bohrQuantumRecordExpectation,pureAt,seq]
  rfl

theorem empty_run (A : Coupling D) (b : Tape 0 → ℝ) :
    run E B g Ω δ i A b =
      ∑ j, Complex.normSq (A j i) * b (fun _ => none) := by
  have he (u : BohrRadiation E 0) : seq E B g Ω δ u = 1 := rfl
  have ht (u : BohrRadiation E 0) : tape E u = fun _ => none := Subsingleton.elim _ _
  simp [run,he,ht]

theorem first (A : Coupling D) (b : Tape (m+1) → ℝ) :
    run E B g Ω δ i A b =
      ∑ y : Option (EmissionFrequency E), run E B g Ω δ i
        (finiteEmissionOperations E B g Ω δ y * A)
        (fun r : Tape m => b (Fin.cons (y.map Subtype.val) r)) := by
  let e : Option (EmissionFrequency E) × BohrRadiation E m ≃ BohrRadiation E (m+1) :=
    Fin.consEquiv (fun _ : Fin (m+1) => Option (EmissionFrequency E))
  have he (y) (u) : tape E (e (y,u)) = Fin.cons (y.map Subtype.val) (tape E u) := by
    funext j
    cases j using Fin.cases <;> simp [e,Fin.consEquiv,tape]
  have hs (y) (u) : seq E B g Ω δ (e (y,u)) =
      seq E B g Ω δ u * finiteEmissionOperations E B g Ω δ y := by
    ext j l
    have hc : bohrRadiationChart E (m+1) (e (y,u),j) =
        (y,bohrRadiationChart E m (u,j)) := by
      simp [e,Fin.consEquiv,bohrRadiationChart]
    unfold seq
    rw [hc, retained_bohr_record_prefix]
    rfl
  unfold run
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl),Fintype.sum_prod_type]
  simp only [hs,mul_assoc,he]

theorem hit {δ : ℝ} (hδ : 0 ≤ δ) (A : Coupling D) (b : Tape m → ℝ)
    (ω : EmissionFrequency E) :
    run E B g Ω δ i (finiteEmissionOperations E B g Ω δ (some ω) * A) b =
      δ * run E B g Ω δ i (kick E B g Ω δ ω * A) b := by
  rw [scale E B g Ω hδ,Matrix.smul_mul]
  simp only [run,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,map_mul,
    Complex.normSq_ofReal,Real.mul_self_sqrt hδ,Finset.mul_sum,mul_assoc]
end Inner

#print axioms Inner.identity
#print axioms Inner.empty_run
#print axioms Inner.first
#print axioms Inner.hit
end SixBirdsBH.Replica.Gravitational.MarkedLimit
