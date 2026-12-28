import SixBirdsBH.Replica.Gravitational.LaunchOccupied

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Launch
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Replica.Gravitational.LogicalEmission NativePurityCone
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open Filter Set
open scoped Matrix Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {N : ℕ} {ε : ℝ}

variable {I : Type*} [Fintype I] {P H : Marks N → Type*}
    [∀ j, Fintype (P j)] [∀ j, Fintype (H j)]

abbrev Output (P : Marks N → Type*) := Σ j, Unit × P j

/-- At stage j the body stores j and the remaining hole.
The radiation stores j, the occupied ray and the released bits.
The body and radiation need not have fixed sizes across j. -/
def joint (M : ∀ j, CMatrix (P j × H j) I) :
    CMatrix (Output P × Sigma H) I :=
  fun p => Matrix.blockDiagonal'
    (fun j => (fun (a : Unit × P j) (b : H j) => M j (a.2,b) : Matrix _ _ (I → ℂ)))
    p.1 p.2

theorem on_body (M : ∀ j, CMatrix (P j × H j) I) (j : Marks N)
    (a : Unit × P j) (b : H j) (i : I) :
    joint M (⟨j,a⟩,⟨j,b⟩) i = M j (a.2,b) i := by
  simp [joint]

theorem off_body (M : ∀ j, CMatrix (P j × H j) I) (j k : Marks N)
    (a : Unit × P j) (b : H k) (h : j ≠ k) (i : I) :
    joint M (⟨j,a⟩,⟨k,b⟩) i = 0 := by
  simp [joint,Matrix.blockDiagonal'_apply_ne _ _ _ h]

def reduce (M : ∀ j, CMatrix (P j × H j) I) (X : CMatrix I I) :=
  partialTraceRight (joint M * X * (joint M)ᴴ)

theorem erased (M : ∀ j, CMatrix (P j × H j) I) (X : CMatrix I I)
    (j l k : Marks N) (a : Unit × P j) (b : Unit × P l) (v : H k)
    (h : j ≠ k ∨ l ≠ k) :
    (joint M * X * (joint M)ᴴ) (⟨j,a⟩,⟨k,v⟩) (⟨l,b⟩,⟨k,v⟩) = 0 := by
  rcases h with h | h <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,off_body M _ _ _ _ h]

/-- Trace over the full body, from the complete coherent joint
operator. X may be any off-diagonal reference block. -/
theorem traced (M : ∀ j, CMatrix (P j × H j) I) (X : CMatrix I I) :
    reduce M X = Matrix.blockDiagonal'
      (fun j => (partialTraceRight (M j * X * (M j)ᴴ)).submatrix
        (Prod.snd : Unit × P j → P j) Prod.snd) := by
  ext ⟨j,a⟩ ⟨l,b⟩
  unfold reduce partialTraceRight
  rw [Fintype.sum_sigma]
  by_cases hj : j = l
  · subst l
    rw [Matrix.blockDiagonal'_apply_eq, Finset.sum_eq_single j]
    · simp [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,on_body]
    · intro k _ h
      exact Finset.sum_eq_zero fun v _ => erased M X j j k a b v (.inl h.symm)
    · simp
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun v _ =>
      erased M X j l k a b v ?_
    exact or_iff_not_imp_left.mpr fun h => fun e => hj ((not_ne_iff.mp h).trans e.symm)

#print axioms joint
#print axioms on_body
#print axioms off_body
#print axioms reduce
#print axioms erased
#print axioms traced
end SixBirdsBH.Replica.Gravitational.Launch
