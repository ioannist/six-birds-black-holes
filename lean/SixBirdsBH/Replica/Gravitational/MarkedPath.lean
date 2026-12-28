import SixBirdsBH.Replica.Gravitational.MarkedKernels
import SixBirdsBH.Replica.Gravitational.RecordKernelEnsemble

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
variable (E : ListOf D) (B : Coupling D) (g Ω δ : ℝ)

abbrev Tape (m : ℕ) := Fin m → Option ℝ

def entry (i j : Fin D) : Option ℝ :=
  if j = i then none else some (E i - E j)

def readAt (i : Fin D) (f : Tape m → ℝ) :=
  bohrPathRecordExpectation E B g Ω δ (pureAt i) m f

theorem empty (i : Fin D) (f : Tape 0 → ℝ) :
    readAt E B g Ω δ i f = f (fun _ => none) := by
  let e := Fin.consEquiv (fun _ : Fin 1 => Fin D)
  unfold readAt bohrPathRecordExpectation
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl),Fintype.sum_prod_type]
  have hr (path : Fin 1 → Fin D) : bohrPathFreqRecord E (N := 0) path = (fun _ => none) :=
    Subsingleton.elim _ _
  simp [hr,bohrPathLaw,pureAt,e,Fin.consEquiv]

theorem peel (i : Fin D) (f : Tape (m+1) → ℝ) :
    readAt E B g Ω δ i f =
      ∑ j : Fin D, bohrTickPopulation E B g Ω δ i j *
        readAt E B g Ω δ j (fun r => f (Fin.cons (entry E i j) r)) := by
  let e : (Fin D × (Fin (m+1) → Fin D)) ≃ (Fin (m+2) → Fin D) :=
    Fin.consEquiv (fun _ => Fin D)
  have he (j : Fin D) (z : Fin (m+1) → Fin D) :
      bohrPathFreqRecord E (e (j,z)) =
        Fin.cons (entry E j (z 0)) (bohrPathFreqRecord E z) := by
    funext x
    refine Fin.cases ?_ ?_ x <;> simp [entry,bohrPathFreqRecord,e,Fin.consEquiv]
  have ht (j : Fin D) (z : Fin (m+1) → Fin D) :
      bohrPathLaw E B g Ω δ (pureAt i) (m+1) (e (j,z)) =
        if i = j then bohrTickPopulation E B g Ω δ i (z 0) *
          ∏ a : Fin m, bohrTickPopulation E B g Ω δ (z a.castSucc) (z a.succ) else 0 := by
    rw [bohrPathLaw,Fin.prod_univ_succ,pureAt,show e (j,z) 0 = j from rfl]
    by_cases h : i = j
    · subst j; rw [if_pos rfl,one_mul,if_pos rfl]; rfl
    · rw [if_neg h,zero_mul,if_neg h]
  unfold readAt bohrPathRecordExpectation
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl),Fintype.sum_prod_type]
  simp_rw [ht,he,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [bohrPathLaw,pureAt,ite_mul,mul_ite,mul_assoc]

#print axioms empty
#print axioms peel
end SixBirdsBH.Replica.Gravitational.MarkedLimit
