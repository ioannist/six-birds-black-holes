import SixBirdsBH.Closure.Smoothness.GuardedNormal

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

open NormalProgramme NormalProgramme.Console
open SixBirdsBH.Decoding PhysicalProcessor SpectralContact

namespace Mail

def digit : (a : Option MeasurementAxis) → LocalOutcome a → Qubit
  | none, _ => 0
  | some _, x => x

def code (a : F → Option MeasurementAxis) (x : LayerOutcome a) : F → Qubit :=
  fun i => digit (a i) (x i)

omit [Fintype F] [DecidableEq F] in
theorem faithful (a : F → Option MeasurementAxis) : Function.Injective (code a) := by
  intro x y he
  funext i
  have hh (t : Option MeasurementAxis) (p q : LocalOutcome t)
      (h : digit t p = digit t q) : p = q := by
    cases t
    · exact Subsingleton.elim (α:=Unit) p q
    · exact h
  exact hh _ _ _ (congrFun he i)

def change (b : I → Qubit) (x : I × Qubit) := (x.1, if b x.1 = 1 then 1-x.2 else x.2)

omit [Fintype I] [DecidableEq I] in
theorem twice (b : I → Qubit) (x : I × Qubit) : change b (change b x) = x := by
  rcases x with ⟨i,z⟩
  fin_cases z <;> by_cases h : b i = 1 <;> simp [change,h]

def tap (b : I → Qubit) := basisEncoding (change b)

theorem latch (b : I → Qubit) :
    (tap b).IsHermitian ∧ tap b * tap b = 1 := by
  have h : (tap b).IsHermitian := by
    ext x y
    have e : y = change b x ↔ x = change b y :=
      ⟨by rintro rfl; rw [twice], by rintro rfl; rw [twice]⟩
    simp [tap,basisEncoding,Matrix.conjTranspose_apply,e,eq_comm]
  have hi : (tap b)ᴴ * tap b = 1 :=
    basisEncoding_isometry _ (Function.LeftInverse.injective (f:=change b) (g:=change b) (twice b))
  rw [h.eq] at hi
  exact ⟨h,hi⟩

theorem issued (b : I → Qubit) (p : Accuracy) :
    (1-tap b).IsHermitian ∧ run (1-tap b) 0 (-Real.pi/2) = tap b ∧ Issued p (tap b) (tap b) := by
  obtain ⟨h,h'⟩ := latch b
  have ha := Matrix.isHermitian_one.sub h
  have he : run (1-tap b) 0 (-Real.pi/2) = tap b := (nominal _).trans (involutive h')
  refine ⟨ha, he, ?_⟩
  have hh := Issued.spin (p:=p) _ ha (-Real.pi/2) (-Real.pi/2)
    (by rw [sub_self,abs_zero]; exact (open_area _ _ _ _).le)
  rwa [he] at hh

theorem copy (b : I → Qubit) :
    tap b * basisEncoding (fun i : I => (i,(0:Qubit))) =
    basisEncoding (fun i => (i,b i)) := by
  ext x i
  rw [mul_basisEncoding]
  have h : change b (i,0) = (i,b i) := by
    unfold change
    dsimp
    generalize b i = z
    fin_cases z <;> rfl
  change basisEncoding (change b) x (i,0) = _
  simp [basisEncoding,h]

end Mail

#print axioms Mail.faithful
#print axioms Mail.twice
#print axioms Mail.latch
#print axioms Mail.issued
#print axioms Mail.copy
end SixBirdsBH.Closure.Smoothness.ProtectedReader
