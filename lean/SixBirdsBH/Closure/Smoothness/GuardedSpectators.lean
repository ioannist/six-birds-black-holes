import SixBirdsBH.Closure.Smoothness.ExecutedFaces

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.ProtectedReader
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open Filter
open scoped Topology
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 1650000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {u d δ : ℝ}
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open SixBirdsBH.Access.TerminalField
open scoped ComplexOrder MatrixOrder
variable [DecidableEq C]

/-- Occupation box for the spectator modes only. The joint register
can be entangled with the emitted modes and the two references. -/
abbrev Far (m n : ℕ) := Fin m → Fin (n+1)
def occ (s : Far m n) : ℕ := ∑ i, (s i).val

theorem gap (s : Far m n) (h : s ≠ 0) : 1 ≤ occ s := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hx : (s i).val ≠ 0 := fun he => hi (Fin.ext he)
  exact (Nat.one_le_iff_ne_zero.mpr hx).trans
    (Finset.single_le_sum (f:=fun i => (s i).val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))

def record (ρ : Density (C × I)) : CQ C I :=
  fun c => ρ.matrix.submatrix (Prod.mk c) (Prod.mk c)

omit [DecidableEq C] [DecidableEq I] in
theorem complete (ρ : Density (C × I)) :
    (∀ c, (record ρ c).PosSemidef) ∧ (∑ c, (record ρ c).trace.re) = 1 := by
  refine ⟨fun c => ρ.positive.submatrix _,?_⟩
  have h := congrArg Complex.re ρ.trace_one
  simpa only [record,Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply,
    Fintype.sum_prod_type,Complex.re_sum,Complex.one_re] using h

def energy (ρ : Density (C × I × Far m n)) :=
  ∑ c, ∑ i, ∑ s, (occ s:ℝ)*(record ρ c (i,s) (i,s)).re

omit [DecidableEq C] [DecidableEq I] in
theorem leakage (ρ : Density (C × I × Far m n)) :
    1 - (∑ c, ∑ i, (record ρ c (i,0) (i,0)).re) ≤ energy ρ := by
  have ht := (complete ρ).2
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Complex.re_sum] at ht
  rw [← ht,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro c _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_ite_eq' Finset.univ 0
    (fun s => (record ρ c (i,s) (i,s)).re) |>.trans
    (if_pos (Finset.mem_univ _)),← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro s _
  have hp := (Complex.le_def.mp ((complete ρ).1 c |>.diag_nonneg (i:=(i,s)))).1
  by_cases hs : s = 0
  · subst s; simp [occ]
  · simp only [if_neg hs,sub_zero]
    exact le_mul_of_one_le_left hp (by exact_mod_cast gap _ hs)

def cost (m : ℕ) (δ : ℝ) := Real.sqrt (m*δ)+m*δ/2
def native (ρ : Density (C × I × Far m n)) : CQ C I :=
  fun c => partialTraceSpec (record ρ c)
def padded (m n : ℕ) (X : CQ C I) : CQ C (I × Far m n) :=
  fun c => X c ⊗ₖ vacProj (0 : Far m n)

theorem enlarge (ρ : Density (C × I × Far m n)) (X : CQ C I)
    (hE : energy ρ ≤ m*δ) (hs : (m:ℝ)*δ ≤ (1/1025:ℝ)^2)
    (hx : halfDistance (native ρ) X ≤ d) :
    cost m δ < 1/1024 ∧ halfDistance (record ρ) (padded m n X) ≤ d+cost m δ :=
  terminal_full_catalogue_cq_ledger_and_spectator_cap 0 (record ρ) (record ρ) X m δ d
    (fun _ => rfl) (complete ρ).1 (complete ρ).2 ((leakage ρ).trans hE) hx hs

#print axioms gap
#print axioms complete
#print axioms leakage
#print axioms enlarge
end SixBirdsBH.Closure.Smoothness.ProtectedReader
