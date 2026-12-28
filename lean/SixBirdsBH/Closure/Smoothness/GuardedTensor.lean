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

/-- The basis of the actual outgoing writer has two oscillators per
released bit. No oscillator belongs to the unreleased part. -/
abbrev Ports (F : Type) (n : ℕ) := F → Pair n

def load (F : Type) [Fintype F] [DecidableEq F] (n : ℕ) :
    CMatrix (Ports F n) (Basis F) := fun y x => ∏ i, (signal n).V (y i) (x i)

theorem load_iso (F : Type) [Fintype F] [DecidableEq F] (n : ℕ) :
    IsEncoding (load F n) := by
  ext x y
  have h : (signal n).Vᴴ * (signal n).V = 1 := (signal n).iso
  have hh (i : F) :
      ∑ a, star ((signal n).V a (x i)) * (signal n).V a (y i) =
        if x i = y i then 1 else 0 := by
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using
      congrFun (congrFun h (x i)) (y i)
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,load,star_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => star ((signal n).V a (x i)) * (signal n).V a (y i))]
  simp only [hh,Matrix.one_apply]
  by_cases hxy : x = y
  · simp [hxy]
  rw [if_neg hxy]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

def writer (F : Type) [Fintype F] [DecidableEq F] (n : ℕ) :
    Frame (Basis F) (Ports F n) := ⟨_,load_iso F n⟩

omit [DecidableEq F] in
theorem support_six (a : Pair n) (x : Qubit) (h : (signal n).V a x ≠ 0) :
    a.1.val + a.2.val = 6 := by
  by_contra hn
  apply h
  change (basisEncoding (support n) * logical) a x = _
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hx : a ≠ support n i := fun ha => hn (ha.symm ▸ six n i)
  simp [basisEncoding,hx]

theorem every_writer (x : Basis F) (a : Ports F n) (h : (writer F n).V a x ≠ 0) (i : F) :
    (a i).1.val + (a i).2.val = 6 := by
  apply support_six (a i) (x i)
  exact fun hi => h (Finset.prod_eq_zero (Finset.mem_univ i) hi)

theorem empty_column (n : ℕ) [IsEmpty F] (x : Basis F) (a : Ports F n) :
    (writer F n).V a x = 1 := by simp [writer,load]

#print axioms load_iso
#print axioms support_six
#print axioms every_writer
#print axioms empty_column
end SixBirdsBH.Closure.Smoothness.ProtectedReader
