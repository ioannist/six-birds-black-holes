import SixBirdsBH.Closure.Smoothness.OccupiedBank

/-! Compatibility on overlapping raw occupation cutoffs, including
the relative phase on a superposition of valid and invalid labels. -/
noncomputable section
open scoped Matrix
namespace SixBirdsBH.Closure.Smoothness.OccupiedOverlap
open SixBirdsQGGR SixBirdsBH.Evaporation ProtectedSlots OccupiedBank OccupiedNativeInlet
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1500000

variable {F : Type} {n m : ℕ} (h : n ≤ m)

def wider (a : Raw n) : Raw m := fun i => (a i).castLE (Nat.add_le_add_right h 2)

theorem code (b : Qubit) : wider h (enc b) = enc b := by
  funext i
  apply Fin.ext
  by_cases hx : i=b <;> simp [wider,enc,hx]

theorem number (a : Raw n) : energy (wider h a) = energy a := rfl

theorem decoded (f : Qubit) (a : Raw n) : flavor f (wider h a) = flavor f a := by
  by_cases ha : energy a = 1
  · obtain ⟨b,rfl⟩ := (one_particle a).mp ha
    rw [code,flavor_enc,flavor_enc]
  · rw [flavor_other _ _ (by rwa [number]),flavor_other _ _ ha]

def raw (a : Rails F n) : Rails F m := fun i => wider h (a i)
def retained (y : Delivered F n) : Delivered F m :=
  (y.1,fun i => (wider h (y.2 i).1,(y.2 i).2))

theorem data (f r : Word F) (a : Rails F n) :
    payload f r (raw h a) = retained h (payload f r a) := by
  apply Prod.ext
  · funext i
    exact decoded h _ _
  · funext i
    simp only [payload,raw,retained,waste,number]
    split <;> simp [code]

variable [Fintype F] [DecidableEq F]

/-- Equality as maps into the larger cutoff, so there is no leak. -/
theorem consistent (f r : Word F) :
    D f r m * basisEncoding (raw h) = basisEncoding (retained h) * D f r n := by
  ext y a
  rw [mul_basisEncoding,entry,data,Matrix.mul_apply,Finset.sum_eq_single (payload f r a)]
  · rw [entry,if_pos rfl]
    have he : phase (raw h a) = phase a := rfl
    simp [basisEncoding,he,ite_mul]
  · intro j _ hj
    rw [entry,if_neg hj,mul_zero]
  · simp

#print axioms code
#print axioms number
#print axioms decoded
#print axioms data
#print axioms consistent
