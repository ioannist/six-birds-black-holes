import SixBirdsBH.Closure.Smoothness.WholeRadiationChart
import SixBirdsBH.Closure.Smoothness.OccupiedContact

/-! The writer and receiver operate on two orthogonal tagged spaces,
including superpositions at the same total number. No number-six projector
is identified with the smaller logical code. -/
noncomputable section
open scoped Matrix Matrix.Norms.Operator Kronecker
namespace SixBirdsBH.Closure.Smoothness.TaggedRadiationContact
open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart OccupiedContact
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1500000

variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] (L B : Frame I J)

def drive := B.V * L.Vᴴ + L.V * B.Vᴴ

omit [DecidableEq J] in
theorem selfAdj : (drive L B)ᴴ = drive L B := by
  simp [drive,add_comm]

theorem complete : (fire (drive L B))ᴴ * fire (drive L B) = 1 := by
  have h : rate • drive L B ∈ skewAdjoint (Matrix J J ℂ) := by
    rw [skewAdjoint.mem_iff]
    change (rate • drive L B)ᴴ = _
    rw [Matrix.conjTranspose_smul,selfAdj,show star rate = -rate by simp [rate],neg_smul]
  exact (Unitary.mem_iff.mp (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint h)).1

omit [DecidableEq J] in
theorem backwards (h : L.Vᴴ * B.V = 0) : B.Vᴴ * L.V = 0 := by
  simpa using congrArg Matrix.conjTranspose h

omit [DecidableEq J] in
theorem turn (h : L.Vᴴ * B.V = 0) : drive L B * L.V = B.V := by
  have g : L.Vᴴ * L.V = 1 := L.iso
  rw [drive,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,g,backwards L B h,
    Matrix.mul_one,Matrix.mul_zero,add_zero]

theorem pulse (h : L.Vᴴ * B.V = 0) :
    fire (drive L B) * L.V = -Complex.I • B.V := by
  have hh : drive L B * B.V = L.V := by
    rw [show drive L B = drive B L by unfold drive; rw [add_comm]]
    exact turn B L (backwards L B h)
  ext a i
  have he := OccupiedContact.transfer (drive L B) (L.V *ᵥ ket i) (B.V *ᵥ ket i)
    (by rw [Matrix.mulVec_mulVec,turn L B h]) (by rw [Matrix.mulVec_mulVec,hh])
  rw [Matrix.mulVec_mulVec,ket,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at he
  exact congrFun he a

theorem untouched (x : J → ℂ) (hx : L.Vᴴ *ᵥ x = 0) (hy : B.Vᴴ *ᵥ x = 0) :
    fire (drive L B) *ᵥ x = x := by
  apply inactive
  rw [drive,Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hx,hy]
  simp

/-- On each valid signal register the two branches acquire exactly
the same phase, including in all the off-diagonal reference blocks. -/
theorem carried (h : L.Vᴴ * B.V = 0) (X : CMatrix (R × I) (R × I)) :
    let U := (1 : CMatrix R R) ⊗ₖ fire (drive L B)
    let A := (1 : CMatrix R R) ⊗ₖ L.V
    let D := (1 : CMatrix R R) ⊗ₖ B.V
    U * (A * X * Aᴴ) * Uᴴ = D * X * Dᴴ := by
  intro U A D
  have he : U * A = -Complex.I • D := by
    unfold U A D
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,pulse L B h,Matrix.kronecker_smul]
  have hg : U * (A * X * Aᴴ) * Uᴴ = (U*A) * X * (U*A)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hg,he,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp [Complex.I_mul_I]

variable (n : ℕ) (f : Qubit)
abbrev Stock (n : ℕ) := Pair n × Qubit × Bool
def raw (n : ℕ) (f : Qubit) (a : Pair n) : Stock n := (a,f,false)
def fixed (n : ℕ) (b : Qubit) : Stock n := (support n 2,b,true)

def source : Frame Qubit (Stock n) where
  V := basisEncoding (raw n f) * (signal n).V
  iso := by
    have hu : (basisEncoding (raw n f))ᴴ * basisEncoding (raw n f) = 1 :=
      basisEncoding_isometry _ (fun _ _ h => congrArg Prod.fst h)
    rw [IsEncoding,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ (basisEncoding _),
      hu,Matrix.one_mul]
    exact (signal n).iso

def memory : Frame Qubit (Stock n) where
  V := basisEncoding (fixed n)
  iso := basisEncoding_isometry _ (fun _ _ h => congrArg (fun z => z.2.1) h)

theorem disjoint : (source n f).Vᴴ * (memory n).V = 0 := by
  have h : (basisEncoding (raw n f))ᴴ * basisEncoding (fixed n) = 0 := by
    ext a b
    rw [mul_basisEncoding]
    simp [Matrix.conjTranspose_apply,basisEncoding,raw,fixed]
  simp only [source,memory,Matrix.conjTranspose_mul,Matrix.mul_assoc,h,Matrix.mul_zero]

/-- The inverse operation is the writer with the opposite initial tag.
The decoder uses the occupied fallback f in the raw sector. -/
theorem both (X : CMatrix (R × Qubit) (R × Qubit)) :
    let A := (1 : CMatrix R R) ⊗ₖ (source n f).V
    let B := (1 : CMatrix R R) ⊗ₖ (memory n).V
    let U := (1 : CMatrix R R) ⊗ₖ fire (drive (source n f) (memory n))
    U * (A * X * Aᴴ) * Uᴴ = B * X * Bᴴ ∧ U * (B * X * Bᴴ) * Uᴴ = A * X * Aᴴ := by
  refine ⟨carried _ _ (disjoint n f) X,?_⟩
  have h := carried (memory n) (source n f) (backwards _ _ (disjoint n f)) X
  rw [show drive (memory n) (source n f) = drive (source n f) (memory n) by
    unfold drive; rw [add_comm]] at h
  exact h

theorem fallback (x : Pair n → ℂ) (hx : (signal n).Vᴴ *ᵥ x = 0) :
    fire (drive (source n f) (memory n)) *ᵥ (basisEncoding (raw n f) *ᵥ x) =
      basisEncoding (raw n f) *ᵥ x := by
  have hi : (basisEncoding (raw n f))ᴴ * basisEncoding (raw n f) = 1 :=
    basisEncoding_isometry _ (fun _ _ h => congrArg Prod.fst h)
  have he : (memory n).Vᴴ * basisEncoding (raw n f) = 0 := by
    ext a b
    rw [mul_basisEncoding]
    simp [memory,Matrix.conjTranspose_apply,basisEncoding,raw,fixed]
  apply untouched
  · simp only [source,Matrix.conjTranspose_mul,Matrix.mulVec_mulVec,Matrix.mul_assoc,hi,Matrix.mul_one,hx]
  · rw [Matrix.mulVec_mulVec,he,Matrix.zero_mulVec]

#print axioms selfAdj
#print axioms complete
#print axioms backwards
#print axioms turn
#print axioms pulse
#print axioms untouched
#print axioms carried
#print axioms disjoint
#print axioms both
#print axioms fallback
