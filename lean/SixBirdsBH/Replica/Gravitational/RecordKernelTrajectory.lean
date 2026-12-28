import SixBirdsBH.Replica.Gravitational.RecordKernelJoint

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.RecordKernel
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open scoped ComplexOrder MatrixOrder
variable {W I : Type*} [MeasurableSpace W] [Fintype I] [DecidableEq I]
variable {n : ℕ}

/-- Energy before the first tick and after each prefix. -/
def trajectory : {n : ℕ} → ℝ → (Fin n → Option ℝ) → Fin (n+1) → ℝ
  | 0, e, _ => fun _ => e
  | n+1, e, r => Fin.cons e (trajectory (n := n) (e - (r 0).getD 0) (Fin.tail r))

theorem trajectory_zero (e : ℝ) (r : Fin n → Option ℝ) : trajectory e r 0 = e := by
  cases n <;> simp [trajectory]

theorem trajectory_step (e : ℝ) (r : Fin n → Option ℝ) (i : Fin n) :
    trajectory e r i.succ = trajectory e r i.castSucc - (r i).getD 0 := by
  induction n generalizing e with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [trajectory,trajectory_zero]
    | succ i =>
      simp only [trajectory,Fin.cons_succ,Fin.castSucc_succ]
      exact ih _ _ _

theorem trajectory_unique (x : Fin (n+1) → ℝ) (r : Fin n → Option ℝ)
    (h : ∀ i, x i.castSucc = x i.succ + (r i).getD 0) : trajectory (x 0) r = x := by
  ext j
  induction j using Fin.induction with
  | zero => exact trajectory_zero _ _
  | succ i ih => rw [trajectory_step,ih,h i,add_sub_cancel_right]

omit [Fintype I] in
theorem classical_energy (E : I → ℝ) (z : Fin (n+1) → I) :
    trajectory (E (z 0)) (bohrPathFreqRecord E z) = fun j => E (z j) := by
  apply trajectory_unique (fun j => E (z j))
  intro i
  by_cases h : z i.succ = z i.castSucc <;> simp [h,bohrPathFreqRecord]

theorem quantum_energy (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (f : BohrRadiation E n) (z : Fin (n+1) → I)
    (h : ∀ i : Fin n, finiteEmissionOperations E O g Ω δ (f i) (z i.succ) (z i.castSucc) ≠ 0) :
    trajectory (E (z 0)) (fun i => (f i).map Subtype.val) = fun j => E (z j) := by
  apply trajectory_unique (fun j => E (z j))
  intro i
  rw [finite_emission_entry_energy E O g Ω δ (f i) (h i)]
  cases f i <;> rfl

/-- A nonzero coherent amplitude has a path in its expansion. This
existence proof does not introduce a transition label in the instrument. -/
theorem witness (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (f : BohrRadiation E n) (j i : I)
    (h : retainedEmissionSequence E O g Ω δ n (bohrRadiationChart E n (f,j)) i ≠ 0) :
    ∃ z : Fin (n+1) → I, z 0 = i ∧ z (Fin.last n) = j ∧
       ∀ k : Fin n, finiteEmissionOperations E O g Ω δ (f k) (z k.succ) (z k.castSucc) ≠ 0 := by
  induction n generalizing i with
  | zero =>
    change (1 : Matrix I I ℂ) j i ≠ 0 at h
    have hh : j = i := by by_contra ht; exact h (Matrix.one_apply_ne ht)
    exact ⟨fun _ => i, rfl,hh.symm,fun k => Fin.elim0 k⟩
  | succ n ih =>
    have hc : bohrRadiationChart E (n+1) (f,j) =
        (f 0, bohrRadiationChart E n (Fin.tail f,j)) := rfl
    rw [hc, retained_bohr_record_prefix] at h
    obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨z,hz,hj,hs⟩ := ih (Fin.tail f) l (left_ne_zero_of_mul hl)
    refine ⟨Fin.cons i z,by simp,?_,?_⟩
    · rw [show Fin.last (n+1) = (Fin.last n).succ from rfl,Fin.cons_succ]
      exact hj
    intro k
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.cons_succ,hz,Fin.castSucc_zero,Fin.cons_zero]
      exact right_ne_zero_of_mul hl
    | succ k =>
      simp only [Fin.cons_succ,Fin.castSucc_succ]
      exact hs k

theorem trajectory_meas (p : Fin n → Bool) :
    Measurable (fun x : ℝ × (Fin n → ℝ) => trajectory x.1 (mask p x.2)) := by
  refine measurable_pi_lambda _ fun j => ?_
  induction j using Fin.induction with
  | zero => simp only [trajectory_zero]; exact measurable_fst
  | succ i ih =>
    simp_rw [trajectory_step]
    apply ih.sub
    unfold mask
    split <;> first | exact measurable_const | exact (measurable_pi_apply i).comp measurable_snd

theorem history_test (f : (Fin (n+1) → ℝ) → (Fin n → Option ℝ) → ℝ)
    (hf : ∀ p : Fin n → Bool,
      Measurable (fun x : (Fin (n+1) → ℝ) × (Fin n → ℝ) => f x.1 (mask p x.2))) :
    JointBorel (fun e r => f (trajectory e r) r) :=
  fun p => (hf p).comp ((trajectory_meas p).prodMk measurable_snd)

#print axioms trajectory_unique
#print axioms classical_energy
#print axioms quantum_energy
#print axioms witness
#print axioms history_test
end SixBirdsBH.Replica.Gravitational.RecordKernel
