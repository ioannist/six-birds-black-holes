import SixBirdsBH.Replica.Gravitational.FermionIntegrate

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


open Set ProbabilityTheory
variable {ι : Type} [Fintype ι] (W : ι → List (Fin 2))

variable (Q : Fin 2 → Fin 2 → ℝ)
  (hQ : ∀ i j, Q i j ∈ Set.Icc (0:ℝ) 1) (hs : ∀ i j, Q i j = Q j i)

def target (w : List (Fin 2)) := synchronizedMixedMoment Q w.get

include hQ in
theorem finite_mem (m : ℕ) :
    (fun j => synchronizedSpinGaussianMoment (n:=m) Q (W j).get) ∈ closure (values W) := by
  let weight (s : Signs m) := synchronizedSpinWeights (c:=2) (n:=m) Q s
  have hw (s) : 0 ≤ weight s := by
    refine Finset.prod_nonneg (fun p _ => synchronized_sign_weight_nonneg _ ?_ _)
    exact ⟨le_trans (by norm_num : (-1:ℝ) ≤ 0) (hQ _ _).1,(hQ _ _).2⟩
  have h := (convex W).sum_mem (w:=weight) (fun s _ => hw s)
    (synchronized_spin_weights_sum Q) (fun s _ => conditional_mem W s)
  have he : (∑ s : Signs m, weight s • (conditional s ∘ W)) =
      (fun j => synchronizedSpinGaussianMoment (n:=m) Q (W j).get) := by
    funext j
    rw [Finset.sum_apply,synchronizedSpinGaussianMoment]
    refine Finset.sum_congr rfl fun s _ => ?_
    have ht (g) : word (batch s g) (W j) =
        orderedFactors (fun i => batch s g ((W j).get i)) :=
      by simp [orderedFactors,word,←List.map_ofFn]
    simp only [Pi.smul_apply,Function.comp_apply,conditional,smul_eq_mul,ht,←mul_div_assoc]
    rfl
  rw [←he]
  exact h

include hQ hs in
theorem target_mem : (target Q ∘ W) ∈ closure (values W) :=
  isClosed_closure.mem_of_tendsto
    (tendsto_pi_nhds.mpr fun j => synchronized_spin_word_tendsto Q hQ hs (W j).get)
    (.of_forall fun m => finite_mem W Q hQ m)

#print axioms finite_mem
#print axioms target_mem
end SixBirdsBH.Replica.Gravitational.Fermion
