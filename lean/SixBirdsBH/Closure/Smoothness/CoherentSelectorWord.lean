import SixBirdsBH.Closure.Smoothness.ControlledWordBounds

/-! The two flags are coherent over n=0,1. The error concerns the
entire operation on every occupation and every external reference. -/
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator Kronecker Real
namespace SixBirdsBH.Closure.Smoothness.CoherentSelectorWord
open SixBirdsQGGR CalibratedPulses PeriodMatchedSelector ControlledWordBounds
open SixBirdsBH.Evaporation (Qubit)
set_option synthInstance.maxSize 1300
set_option maxHeartbeats 1500000

theorem flip_unit : X ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change Xᴴ * X = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply,Matrix.mul_apply,X]

theorem target_unit (n j : ℕ) : target n j ∈ Matrix.unitaryGroup Qubit ℂ := by
  by_cases hn : n=j
  · rw [target,if_pos hn,← resonant_flip (q:=1) (by norm_num)]
    exact SpectralContact.unitary (hermitian _ _) _ _
  · rw [target,if_neg hn]
    exact one_mem _

def flags (n : ℕ) := X * (target n 1 * target n 0)

def actual (n : ℕ) (b : ℝ) :=
  X * (contact ((n:ℝ)-1) (periods b) * contact ((n:ℝ)-0) (periods b))

theorem both (n : ℕ) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    Close (actual n b) (flags n) (2*b) := by
  have hh (j : ℕ) : Close (contact ((n:ℝ)-j) (periods b)) (target n j) b :=
    ⟨SpectralContact.unitary (hermitian _ _) _ _,target_unit _ _,uniform _ _ hb hu⟩
  simpa [actual,flags,two_mul] using
    (ControlledWordBounds.exact flip_unit).mul ((hh 1).mul (hh 0))

theorem coherent (n : ℕ) :
    flags n *ᵥ OccupiedContact.ket 0 =
      if n ≤ 1 then -Complex.I • OccupiedContact.ket 0 else OccupiedContact.ket 1 := by
  have hx : X * X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X,Matrix.mul_apply]
  have h1 : X *ᵥ OccupiedContact.ket 0 = OccupiedContact.ket 1 := by
    funext j
    fin_cases j <;> simp [X,OccupiedContact.ket]
  rcases n with _|(_|n)
  · simp [flags,target,Matrix.neg_mulVec,Matrix.smul_mulVec,hx]
  · simp [flags,target,Matrix.neg_mulVec,Matrix.smul_mulVec,hx]
  · simp [flags,target,h1]

theorem full (N : ℕ) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    Close (Matrix.blockDiagonal fun n : Fin (N+1) => actual n b)
      (Matrix.blockDiagonal fun n : Fin (N+1) => flags n) (2*b) :=
  parallel _ _ (by positivity) fun n => both n hb hu

theorem extended (N : ℕ) (R : Type) [Fintype R] [DecidableEq R]
    (ρ : Density (R × (Qubit × Fin (N+1)))) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    let A := (1 : CMatrix R R) ⊗ₖ Matrix.blockDiagonal fun n : Fin (N+1) => actual n b
    let B := (1 : CMatrix R R) ⊗ₖ Matrix.blockDiagonal fun n : Fin (N+1) => flags n
    (1/2:ℝ)*traceNorm (A * ρ.matrix * Aᴴ - B * ρ.matrix * Bᴴ) ≤ 2*b :=
  ((full N hb hu).ref R).state ρ

#print axioms flip_unit
#print axioms target_unit
#print axioms both
#print axioms coherent
#print axioms full
#print axioms extended
