import SixBirdsBH.Limits.NativeCoherentClassical

/-!
Direct necessity for the original E_F-retaining native source. Decoupling
kills off-diagonal reference/complement blocks. Fixing E_F isolates an
actual formation input, so the constructed native overlap quartic vanishes.
No recovery channel, flat-access law, or decoder-sufficiency theorem is used.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Limits.NativeDecouplingOverlap
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeCutPolynomials SixBirdsBH.Limits.NativeCoherentClassical

section GenericComplement
variable {R A C : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

theorem decoupled_offdiag_entry (ρ : Density (R × (A × C))) (hd : Decoupled ρ)
    (r s : R) (hrs : r ≠ s) (c d : C) :
    (complementJoint ρ).matrix (r,c) (s,d) = 0 := by
  obtain ⟨σ,hσ⟩ := hd
  have h := congrArg (fun τ : Density (R × C) => τ.matrix (r,c) (s,d)) hσ
  simpa only [Density.tensor, Matrix.kronecker_apply, maximallyMixed,
    Matrix.diagonal_apply, if_neg hrs, zero_mul] using h

/-- This raw matrix form also applies before choosing an explicit pure ket. -/
theorem decoupled_offdiag_sum (ρ : Density (R × (A × C))) (hd : Decoupled ρ)
    (r s : R) (hrs : r ≠ s) (c d : C) :
    (∑ a, ρ.matrix (r,(a,c)) (s,(a,d))) = 0 := by
  change (complementJoint ρ).matrix (r,c) (s,d) = 0
  exact decoupled_offdiag_entry ρ hd r s hrs c d

/-- Explicit pure-amplitude necessity. The pure-state matrix equality is
the actual amplitude representation, not an overlap or recovery premise. -/
theorem decoupled_amplitude_inner_zero (ρ : Density (R × (A × C)))
    (ψ : R → A → C → ℂ)
    (hp : ρ.matrix = Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2)
      (star (fun p => ψ p.1 p.2.1 p.2.2)))
    (hd : Decoupled ρ) (r s : R) (hrs : r ≠ s) (c d : C) :
    (∑ a, ψ r a c * star (ψ s a d)) = 0 := by
  rw [← complementJoint_entry ρ ψ hp]
  exact decoupled_offdiag_entry ρ hd r s hrs c d

end GenericComplement

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

/-- Raw basis labels, with physical diary and formation separate from their
inaccessible reference partners and with actual fixed zero spectators. -/
def basisSeed (r : Basis D) (f : Basis F) : Physical D F Z :=
  Sum.elim r (Sum.elim f (zeroWord Z))

theorem basisSeed_eq_iff (p : Physical D F Z) (r : Basis D) (f : Basis F) :
    p = basisSeed (Z:=Z) r f ↔
      (fun d => p (.inl d)) = r ∧
      (fun z => p (.inr (.inr z))) = zeroWord Z ∧
      (fun k => p (.inr (.inl k))) = f := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨hr,hz,hf⟩
    funext w
    rcases w with d | f | z
    · exact congrFun hr d
    · exact congrFun hf f
    · exact congrFun hz z

theorem basisSeed_flags (d : D → Bool) (f : F → Bool) :
    basisSeed (Z:=Z) (flagWord d) (flagWord f) =
      flagWord (classicalFlags (Z:=Z) d f) := by
  funext w
  rcases w with d | f | z <;> rfl

/-- Product of the two actual Bell density coefficients, not an assumed
source-normalization or purification weight. -/
def sourceWeight (D F : Type*) [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] : ℂ :=
  (Fintype.card (Basis D) : ℂ)⁻¹ * (Fintype.card (Basis F) : ℂ)⁻¹

theorem sourceWeight_ne_zero : sourceWeight D F ≠ 0 := by
  have hd : (Fintype.card (Basis D) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α:=Basis D)
  have hf : (Fintype.card (Basis F) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α:=Basis F)
  exact mul_ne_zero (inv_ne_zero hd) (inv_ne_zero hf)

/-- An actual Ref/E_F matrix block of the original purified constructor
isolates precisely one physical diary/formation basis input on each side. -/
theorem coherentInitial_entry (p q : Physical D F Z)
    (r s : Basis D) (f g : Basis F) :
    (coherentInitial (D:=D) (F:=F) (Z:=Z)).matrix
      (p,Sum.elim r f) (q,Sum.elim s g) =
        sourceWeight D F *
          (if p = basisSeed (Z:=Z) r f then 1 else 0) *
          (if q = basisSeed (Z:=Z) s g then 1 else 0) := by
  classical
  change
    ((bellDensity (Basis D)).matrix
      ((fun d => p (.inl d)),r) ((fun d => q (.inl d)),s) *
      (basisState (zeroWord Z)).matrix
        (fun z => p (.inr (.inr z))) (fun z => q (.inr (.inr z)))) *
      (bellDensity (Basis F)).matrix
        ((fun k => p (.inr (.inl k))),f)
        ((fun k => q (.inr (.inl k))),g) = _
  simp only [bell_density_entry, basisState, Density.pure, Matrix.vecMulVec_apply,
    Pi.star_apply, basisSeed_eq_iff, sourceWeight]
  split_ifs <;> simp_all

/-- Evolve that constructor by arbitrary physical U, retain the actual
access cut, and keep both complement-wire and E_F indices explicit. -/
theorem coherentState_entry
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (A : Finset (ClassicalWires D F Z))
    (r s : Basis D) (a b : Basis (Selected A))
    (z w : Basis (Unselected A)) (f g : Basis F) :
    (coherentState U hU A).matrix (r,(a,(z,f))) (s,(b,(w,g))) =
      sourceWeight D F *
        U ((physicalSelectionChart A).symm (a,z)) (basisSeed (Z:=Z) r f) *
        star (U ((physicalSelectionChart A).symm (b,w)) (basisSeed (Z:=Z) s g)) := by
  classical
  change (physicalEvolution U hU (coherentInitial (D:=D) (F:=F) (Z:=Z))).matrix
    ((physicalSelectionChart A).symm (a,z),Sum.elim r f)
    ((physicalSelectionChart A).symm (b,w),Sum.elim s g) = _
  rw [physicalEvolution, physical_encode_entry _ U hU]
  simp [coherentInitial_entry, mul_ite, ite_mul] <;> ring <;> simp

/-- Fixing the actual E_F label on each side isolates the original physical
column pair. No formation averaging, recovery channel, or flatness is used. -/
theorem native_decoupled_crossInner_zero
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (A : Finset (ClassicalWires D F Z)) (hd : Decoupled (coherentState U hU A))
    (r s : Basis D) (hrs : r ≠ s) (f g : Basis F)
    (z w : Basis (Unselected A)) :
    crossInner (physicalSelectionChart A) U
      (basisSeed (Z:=Z) r f) (basisSeed (Z:=Z) s g) z w = 0 := by
  classical
  have h := decoupled_offdiag_sum (coherentState U hU A) hd s r
    (Ne.symm hrs) (w,g) (z,f)
  simp_rw [coherentState_entry] at h
  have he : sourceWeight D F *
      crossInner (physicalSelectionChart A) U
        (basisSeed (Z:=Z) r f) (basisSeed (Z:=Z) s g) z w = 0 := by
    rw [crossInner, Finset.mul_sum]
    calc
      _ = ∑ a : Basis (Selected A), sourceWeight D F *
          U ((physicalSelectionChart A).symm (a,w)) (basisSeed (Z:=Z) s g) *
          star (U ((physicalSelectionChart A).symm (a,z)) (basisSeed (Z:=Z) r f)) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = 0 := h
  exact (mul_eq_zero.mp he).resolve_left sourceWeight_ne_zero

theorem native_decoupled_overlap_zero
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (A : Finset (ClassicalWires D F Z)) (hd : Decoupled (coherentState U hU A))
    (r s : Basis D) (hrs : r ≠ s) (f g : Basis F) :
    MvPolynomial.eval (coordinates U)
      (overlapPolynomial (physicalSelectionChart A)
        (basisSeed (Z:=Z) r f) (basisSeed (Z:=Z) s g)) = 0 := by
  rw [eval_overlapPolynomial]
  apply (overlap_zero_iff _ _ _ _).mpr
  intro z w
  exact native_decoupled_crossInner_zero U hU A hd r s hrs f g z w

/-- Direct necessity for the exact original catalogue criterion, including
every pair of formation inputs and the inaccessible E_F purification. -/
theorem original_decoupled_overlap_zero
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (A : Finset (ClassicalWires D F Z)) (hd : Decoupled (coherentState U hU A))
    (d e : D → Bool) (f g : F → Bool) (hne : d ≠ e) :
    MvPolynomial.eval (coordinates U)
      (overlapPolynomial (physicalSelectionChart A)
        (flagWord (classicalFlags (Z:=Z) d f))
        (flagWord (classicalFlags (Z:=Z) e g))) = 0 := by
  have hrs : flagWord d ≠ flagWord e := fun h => hne (flagWord_injective h)
  simpa only [basisSeed_flags] using
    native_decoupled_overlap_zero U hU A hd (flagWord d) (flagWord e) hrs
      (flagWord f) (flagWord g)

#print axioms decoupled_offdiag_entry
#print axioms decoupled_offdiag_sum
#print axioms decoupled_amplitude_inner_zero
#print axioms basisSeed
#print axioms basisSeed_eq_iff
#print axioms basisSeed_flags
#print axioms sourceWeight
#print axioms sourceWeight_ne_zero
#print axioms coherentInitial_entry
#print axioms coherentState_entry
#print axioms native_decoupled_crossInner_zero
#print axioms native_decoupled_overlap_zero
#print axioms original_decoupled_overlap_zero

end SixBirdsBH.Limits.NativeDecouplingOverlap
