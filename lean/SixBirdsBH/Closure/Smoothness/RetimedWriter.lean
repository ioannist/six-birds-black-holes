import SixBirdsBH.Closure.Smoothness.RetimedParallel
import SixBirdsBH.Closure.Smoothness.TaggedRadiationContact

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart
open TaggedRadiationContact OccupiedContact
set_option synthInstance.maxSize 1300
variable {R : Type} [Fintype R] [DecidableEq R] (n : ℕ) (f : Qubit)

def issued (ρ : Density (R × Qubit)) : Square (R × Stock n) :=
  let B := joint (memory n) R
  let U := (1 : Square R) ⊗ₖ fire (TaggedRadiationContact.drive (source n f) (memory n))
  U * (B * ρ.matrix * Bᴴ) * Uᴴ

/-- All previous misses, controllers and spent banks may be in R.
There is no success test on the supplied qubit. -/
theorem writer (ρ : Density (R × Qubit)) :
    let V := joint (source n f) R
    OnCode (V * Vᴴ) (eval (issued n f ρ)) := by
  intro V
  have he : issued n f ρ = V * ρ.matrix * Vᴴ := (both n f ρ.matrix).2
  rw [he]
  exact prepared (source n f) ρ

def rail (O : Square (Pair n)) := O ⊗ₖ (1 : Square (Qubit × Bool))

theorem fresh (O : Square (Pair n)) :
    (source n f).Vᴴ * rail n O * (source n f).V =
      (WholeRadiationChart.signal n).Vᴴ * O * (WholeRadiationChart.signal n).V := by
  have he : (basisEncoding (raw n f))ᴴ * rail n O * basisEncoding (raw n f) = O := by
    rw [basisEncoding_compression]
    ext i j
    simp [rail,raw,Matrix.kroneckerMap_apply]
  simp only [source,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rail n O),← Matrix.mul_assoc (basisEncoding _).conjTranspose,
    ← Matrix.mul_assoc (basisEncoding _).conjTranspose, he]

theorem fresh_pair (O Y : Square (Pair n)) :
    (source n f).Vᴴ * (rail n O * rail n Y) * (source n f).V =
      (WholeRadiationChart.signal n).Vᴴ * (O*Y) * (WholeRadiationChart.signal n).V := by
  unfold rail
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  exact fresh n f (O*Y)
end Source

#print axioms Source.writer
#print axioms Source.fresh
#print axioms Source.fresh_pair
end SixBirdsBH.Closure.Smoothness.NarrowStation
