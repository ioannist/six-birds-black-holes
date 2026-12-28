import SixBirdsBH.Replica.Gravitational.HardRecordMatrix

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardRecord
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open SoftClock BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi : ℝ} {D : ℕ}

open BohrSourcePriors

abbrev Band := Option (ℝ × ℝ)
def Admitted (h : 0 < l) (C : ℝ) (J : Band) : Prop :=
  match J with
  | none => True
  | some (u,v) => 0 < (bohrEquilibriumEnergyLaw h C : Measure ℝ) (Icc u v)

def slots (E : ListOf D) : Band → Finset (Fin D)
  | none => Finset.univ
  | some (u,v) => Finset.univ.filter (fun i => E i ∈ Icc u v)

def filled (E : ListOf D) (J : Band) :=
  if (slots E J).Nonempty then slots E J else Finset.univ

def wt (β : ℝ) (E : ListOf D) (i : Fin D) := Real.exp (-(β * E i))

/-- Agree with the original conditional weights whenever they are
defined. Use the full prior only on an empty finite selection. -/
def gibbs (β : ℝ) (E : ListOf D) (J : Band) := BohrSourcePriors.population (wt β E) (filled E J)

theorem normalized (β : ℝ) (E : ListOf D) (J : Band) :
    (∀ i, 0 ≤ gibbs β E J i) ∧ (0 < D → ∑ i, gibbs β E J i = 1) := by
  constructor
  · intro i
    unfold gibbs BohrSourcePriors.population wt
    split <;> positivity
  · intro hd
    have hu : (filled E J).Nonempty := by
      unfold filled
      split
      · assumption
      · exact ⟨⟨0,hd⟩,Finset.mem_univ _⟩
    have ht := Finset.sum_pos (s := filled E J) (fun i _ => show 0 < wt β E i from
      Real.exp_pos _) hu
    simp [gibbs,BohrSourcePriors.population,Finset.sum_ite_mem,← Finset.sum_div,ht.ne']

def Rich (β z : ℝ) (E : ListOf D) (J : Band) : Prop :=
  (slots E J).Nonempty ∧ (∀ i, gibbs β E J i ≤ 1 / ((D:ℝ)*z))

theorem unconditioned (h : 0 < l) (hC : 0 < C) (hβ : 0 ≤ β) (hd : 0 < D)
    (a : ℝ) (x : ListOf D) :
    Rich β (Real.exp (-(β*(2*C)))) (energy l a C x) none := by
  let E := energy l a C x
  let z := Real.exp (-(β*(2*C)))
  have hz : 0 < z := Real.exp_pos _
  have hp := radius_pos h
  have he (i : Fin D) : 0 ≤ E i ∧ E i ≤ 2*C := by
    refine ⟨hard_bohr_energy_nonneg hp hC.le (latent l a x) i,?_⟩
    have hu : -bohrRawRadius l ≤ min (bohrRawRadius l)
        (max (-bohrRawRadius l) (latent l a x i)) := le_min (by linarith) (le_max_left _ _)
    have ht := (le_div_iff₀ hp).mpr (show (-1:ℝ)*bohrRawRadius l ≤
      min (bohrRawRadius l) (max (-bohrRawRadius l) (latent l a x i)) by simpa using hu)
    unfold E energy hardBohrEnergy
    nlinarith
  have hw (i) : z ≤ wt β E i ∧ wt β E i ≤ 1 :=
    ⟨Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (he i).2 hβ)),
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (he i).1))⟩
  have ht : (D:ℝ)*z ≤ ∑ j, wt β E j := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hw i).1)
  have hn := normalized_selection (wt β E) Finset.univ
    (fun i => ⟨(hz.trans_le (hw i).1).le,(hw i).2⟩) (mul_pos (by positivity) hz) ht
  refine ⟨⟨⟨0,hd⟩,Finset.mem_univ _⟩,fun i => ?_⟩
  simpa only [gibbs,filled,slots,ite_self] using (hn.2 i).2

#print axioms normalized
#print axioms unconditioned
end SixBirdsBH.Replica.Gravitational.HardRecord
