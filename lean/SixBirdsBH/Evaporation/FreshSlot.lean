import SixBirdsBH.Evaporation.ScheduleEmission
import SixBirdsBH.Decoding.Status.SourceWord

/-! UNCOMPILED root construction. No successful compiler receipt is claimed.

Original P1.CIRCUIT bridge: a fresh independent zero slot, the literal existing
three-CX SWAP, and trace of the reset old slot give the active-register emission
diagram on the WHOLE retained density. Arbitrary source/reference correlations
are allowed. This is not a Python interpreter or a sampler-uniformity theorem.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation.FreshSlot
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
open SixBirdsBH.Decoding.Status.Source

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Literal three-CX gate denotation, with every retained coordinate untouched. -/
def freshSwap (A : Type*) [Fintype A] [DecidableEq A] :
    CMatrix (A × (Qubit × Qubit)) (A × (Qubit × Qubit)) :=
  (1 : CMatrix A A) ⊗ₖ relocate twoBasisEquiv (placedWordMatrix swapWord)

theorem freshSwap_isometry : IsEncoding (freshSwap A) := by
  have hs := relocate_isometry twoBasisEquiv (placedWordMatrix swapWord)
    (placedWord_isometry swapWord)
  change (relocate twoBasisEquiv (placedWordMatrix swapWord))ᴴ *
    relocate twoBasisEquiv (placedWordMatrix swapWord) = 1 at hs
  change (freshSwap A)ᴴ * freshSwap A = 1
  unfold freshSwap
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hs]
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]

def swapBasis (a : A × (Qubit × Qubit)) : A × (Qubit × Qubit) :=
  (a.1,(a.2.2,a.2.1))

def swapEquiv (A : Type*) : (A × (Qubit × Qubit)) ≃ (A × (Qubit × Qubit)) where
  toFun := swapBasis
  invFun := swapBasis
  left_inv _ := rfl
  right_inv _ := rfl

theorem freshSwap_entry (a b : A × (Qubit × Qubit)) :
    freshSwap A a b = if b = swapBasis a then 1 else 0 := by
  rcases a with ⟨a,i,j⟩
  rcases b with ⟨b,k,l⟩
  rw [freshSwap, Matrix.kronecker_apply, swap_word_pair]
  by_cases hA : a = b <;>
    by_cases h₁ : i = l <;>
    by_cases h₂ : j = k <;>
    simp [Matrix.one_apply, swapBasis, Prod.mk.injEq, hA, h₁, h₂, eq_comm]

/-- Actual unitary conjugation equals the earned basis permutation on EVERY
correlated density; no desired branch law or source-recognition field is used. -/
theorem freshSwap_encode (ρ : Density (A × (Qubit × Qubit))) :
    ρ.encode (freshSwap A) freshSwap_isometry = ρ.reindex (swapEquiv A) := by
  apply density_ext
  ext a b
  simp [Density.encode, Density.reindex, Matrix.mul_apply,
    Matrix.conjTranspose_apply, freshSwap_entry, swapEquiv, swapBasis]

/-- Keep new radiation and the rest, move only the old reset slot to the
rightmost discard position. Both positions have Qubit type but distinct roles. -/
def afterFreshSwap (ρ : Density (A × Qubit)) : Density ((A × Qubit) × Qubit) :=
  ((((ρ.tensor (basisState (0 : Qubit))).reindex (Equiv.prodAssoc A Qubit Qubit)).encode
    (freshSwap A) freshSwap_isometry).reindex (emissionRegroup A Qubit Qubit))

/-- Strong full-state identity BEFORE discarding: the old hole slot really is
reset to an independent zero and the whole old source has moved to the new slot. -/
theorem afterFreshSwap_full (ρ : Density (A × Qubit)) :
    afterFreshSwap ρ = ρ.tensor (basisState (0 : Qubit)) := by
  unfold afterFreshSwap
  rw [freshSwap_encode, density_reindex_trans, density_reindex_trans]
  have he : (Equiv.prodAssoc A Qubit Qubit).trans ((swapEquiv A).trans
      (emissionRegroup A Qubit Qubit)) = Equiv.refl ((A × Qubit) × Qubit) := by
    apply Equiv.ext
    rintro ⟨⟨a,q⟩,r⟩
    rfl
  rw [he]
  apply density_ext
  rfl

def retainFresh (ρ : Density (A × Qubit)) : Density (A × Qubit) :=
  (afterFreshSwap ρ).marginalRight

theorem retainFresh_return (ρ : Density (A × Qubit)) : retainFresh ρ = ρ := by
  unfold retainFresh
  rw [afterFreshSwap_full, density_tensor_marginal]

def emittedRegroup (A B : Type*) : ((A × B) × Qubit) ≃ ((A × Qubit) × B) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Physical emission including fresh zero, actual SWAP and discarded reset;
A includes all earlier radiation, B all remaining hole/reference coordinates. -/
def freshEmission (ρ : Density (A × (B × Qubit))) : Density ((A × Qubit) × B) :=
  (retainFresh (ρ.reindex (Equiv.prodAssoc A B Qubit).symm)).reindex (emittedRegroup A B)

theorem freshEmission_return (ρ : Density (A × (B × Qubit))) :
    freshEmission ρ = ρ.reindex (emissionRegroup A B Qubit) := by
  unfold freshEmission
  rw [retainFresh_return, density_reindex_trans]
  apply density_ext
  rfl

variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] {order : P ≃ Fin n}

/-- Return on the ACTUAL original legal schedule after the step's interior
gates. Every legal time, every complete initial density, all original Ref/E_F
correlations: this is the original emission chart, not a comparison fixture. -/
theorem schedule_fresh_slot_return (S : LegalSchedule order)
    (ρ : Density (Basis P × Basis E)) (t : ℕ) (ht : t < n) :
    freshEmission (((S.state ρ (t+1)).reindex (LegalSchedule.chart (E:=E) order t)).reindex
      (Equiv.prodCongr (Equiv.refl _) (splitComplementBasis order t ht))) =
    ((S.state ρ (t+1)).reindex (LegalSchedule.chart (E:=E) order (t+1))).reindex
      (Equiv.prodCongr (radiationSuccessorBasis order t ht) (Equiv.refl _)) := by
  rw [freshEmission_return]
  simp only [density_reindex_trans]
  rw [Equiv.trans_assoc, schedule_emission_diagram]

#print axioms freshSwap_isometry
#print axioms freshSwap_encode
#print axioms afterFreshSwap_full
#print axioms retainFresh_return
#print axioms freshEmission_return
#print axioms schedule_fresh_slot_return
end SixBirdsBH.Evaporation.FreshSlot
