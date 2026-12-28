import SixBirdsBH.Replica.Gravitational.FermionMoments

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


open Set ProbabilityTheory


variable (Q : Fin 2 → Fin 2 → ℝ)
  (hQ : ∀ i j, Q i j ∈ Set.Icc (0:ℝ) 1) (hs : ∀ i j, Q i j = Q j i)

include hQ hs in
theorem dense : ∃ H : ℕ → Tests, (∀ j, H j ∈ bank) ∧ Tendsto H atTop (𝓝 (target Q)) := by
  obtain ⟨w,hw⟩ := exists_surjective_nat (List (Fin 2))
  have ha (j : ℕ) : ∃ u ∈ bank, ∀ i ≤ j, dist (target Q (w i)) (u (w i)) < 1 / (j+1:ℝ) := by
    let W (i : Fin (j+1)) := w i.val
    obtain ⟨v,⟨u,hu,rfl⟩,he⟩ := Metric.mem_closure_iff.mp
      (target_mem W Q hQ hs) (1/(j+1:ℝ)) (by positivity)
    exact ⟨u,hu,fun i hi =>
      (dist_le_pi_dist _ _ (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (j+1))).trans_lt he⟩
  choose H hH h using ha
  refine ⟨H,hH,tendsto_pi_nhds.mpr fun x => ?_⟩
  obtain ⟨i,rfl⟩ := hw x
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_ge_atTop i,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const he] with j hj hε
  rw [dist_comm]
  exact (h j i hj).trans hε

theorem slow (P : ℕ → ℕ → Prop) (h : ∀ j, ∀ᶠ i in atTop, P j i) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ ∀ᶠ i in atTop, P (r i) i := by
  classical
  let r (i : ℕ) := Nat.findGreatest (fun j => P j i) i
  refine ⟨r,tendsto_atTop.2 fun j => ?_,?_⟩
  · filter_upwards [h j,eventually_ge_atTop j] with i hi hj
    exact Nat.le_findGreatest hj hi
  filter_upwards [h 0] with i hi
  exact Nat.findGreatest_spec (P:=fun j => P j i) (Nat.zero_le i) hi

#print axioms dense
#print axioms slow
end SixBirdsBH.Replica.Gravitational.Fermion
