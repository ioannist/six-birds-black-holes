import SixBirdsBH.Closure.Smoothness.ExecutedFaces

/-! Record the original filter even when a later physical copy fails.
The projective Kraus decomposition is taken after the inert coin has
been restricted away. No result or success predicate is fed forward. -/
noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator
namespace SixBirdsBH.Closure.Smoothness.Executed
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

variable {I J R G C O K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G] [Fintype C]
    [Fintype O] [DecidableEq O] [Fintype K] [Fintype L]

def proj (f : I → Qubit) (s : Qubit) : CMatrix I I :=
  Matrix.diagonal fun i => if f i = s then 1 else 0
def twist (f : I → Qubit) (u : Qubit) : CMatrix I I :=
  Matrix.diagonal fun i => if u = 1 ∧ f i = 1 then -1 else 1

theorem phase_split (f : I → Qubit) (X : CMatrix I I) :
    (1/2 : ℂ) • (∑ u, twist f u * X * (twist f u)ᴴ) =
      ∑ s, proj f s * X * (proj f s)ᴴ := by
  ext i j
  simp only [Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,proj,twist,
    Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.star_apply]
  generalize f i = a
  generalize f j = b
  fin_cases a <;> fin_cases b <;> norm_num <;> ring

def remember (f : I → Qubit) : KrausFamily I (I × Qubit) Qubit where
  op s := (newBit I s).V * proj f s
  complete := by
    have hu (s : Qubit) : ((newBit I s).V * proj f s)ᴴ * ((newBit I s).V * proj f s) =
        (proj f s)ᴴ * proj f s := by
      have hh : (newBit I s).Vᴴ * (newBit I s).V = 1 := (newBit I s).iso
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (newBit I s).Vᴴ,
        hh, Matrix.one_mul]
    rw [Fin.sum_univ_two,hu,hu]
    ext i j
    by_cases h : i = j
    · subst j
      generalize h : f i = a
      fin_cases a <;> simp [proj,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,h]
    · simp [proj,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,h]

theorem branch_entry (f : I → Qubit) (ρ : Density I) (i j : I) (u v : Qubit) :
    ((remember f).apply ρ).matrix (i,u) (j,v) =
      if u = v then (proj f u * ρ.matrix * (proj f u)ᴴ) i j else 0 := by
  have he (s : Qubit) :
      ((newBit I s).V * proj f s) * ρ.matrix * ((newBit I s).V * proj f s)ᴴ =
      (newBit I s).V * (proj f s * ρ.matrix * (proj f s)ᴴ) * (newBit I s).Vᴴ := by
    simp [Matrix.mul_assoc]
  simp only [remember,KrausFamily.apply,krausMap,he,Fin.sum_univ_two,Matrix.add_apply]
  fin_cases u <;> fin_cases v <;>
    simp [newBit,Matrix.mul_apply,Matrix.conjTranspose_apply,basisEncoding,eq_comm]

theorem forget_history (f : I → Qubit) (ρ : Density I) :
    ((remember f).apply ρ).marginalRight.matrix =
      (1/2 : ℂ) • (∑ u, twist f u * ρ.matrix * (twist f u)ᴴ) := by
  rw [phase_split]
  ext i j
  simp [Density.marginalRight,partialTraceRight,branch_entry,Matrix.sum_apply]

/-- Refining the already dephased state leaves every matrix unit
unchanged when the historical label is ignored. -/
theorem refine_twice (f : I → Qubit) (ρ : Density I) :
    let τ := ((remember f).apply ρ).marginalRight
    ((remember f).apply τ).marginalRight.matrix = τ.matrix := by
  intro τ
  have hh (X : Density I) (i j : I) :
      ((remember f).apply X).marginalRight.matrix i j =
      if f i = f j then X.matrix i j else 0 := by
    rw [forget_history,phase_split]
    simp only [Fin.sum_univ_two,Matrix.add_apply,proj,Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.star_apply]
    generalize f i = a
    generalize f j = b
    fin_cases a <;> fin_cases b <;> simp
  ext i j
  rw [hh]
  dsimp only [τ]
  rw [hh]
  split <;> rfl

#print axioms refine_twice
#print axioms phase_split
#print axioms remember
#print axioms branch_entry
#print axioms forget_history
end SixBirdsBH.Closure.Smoothness.Executed
