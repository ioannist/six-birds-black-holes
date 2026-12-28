import SixBirdsBH.Closure.Smoothness.CausalBellBoundary

/-! A narrow positive return after the causal binary-instrument obstruction.
Coarsened fine Bell measurement and binary Bell Luders have equal weighted
reference branches ONLY AFTER AB is discarded. No post-AB continuation or
full compiled-context equivalence is asserted. The distributed circuit
realizing the fine instrument is a separate exact finite construction.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.Smoothness.TerminalBellReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access SixBirdsBH.Instruments

abbrev AB := Qubit × Qubit

def binaryBranch (b : Bool) (X : CMatrix AB AB) : CMatrix AB AB :=
  (luders binaryBellPOVM binary_bell_projective).branch b X

def fineBranch (b : Bool) (X : CMatrix AB AB) : CMatrix AB AB :=
  if b then bellPOVM.effect (0,0) * X * bellPOVM.effect (0,0)
  else ∑ r : AB, if r = (0,0) then 0 else bellPOVM.effect r * X * bellPOVM.effect r

private theorem projector_trace (r : AB) (X : CMatrix AB AB) :
    Matrix.trace (bellPOVM.effect r * X * bellPOVM.effect r) =
      Matrix.trace (bellPOVM.effect r * X) := by
  rw [Matrix.trace_mul_cycle, bell_povm_projective]

/-- Equality for arbitrary complex matrices, not only density states.
This is precisely the block identity needed to retain correlated Ref. -/
theorem terminal_trace_return (b : Bool) (X : CMatrix AB AB) :
    Matrix.trace (fineBranch b X) = Matrix.trace (binaryBranch b X) := by
  classical
  cases b
  · let f : AB → ℂ := fun r => Matrix.trace (bellPOVM.effect r * X)
    have ht : (∑ r : AB, f r) = Matrix.trace X := by
      dsimp only [f]
      rw [← Matrix.trace_sum, ← Matrix.sum_mul, bellPOVM.complete, Matrix.one_mul]
    have hs : (∑ r : AB, if r = (0,0) then 0 else f r) + f (0,0) = ∑ r : AB, f r := by
      calc
        _ = (∑ r : AB, if r = (0,0) then 0 else f r) +
            (∑ r : AB, if r = (0,0) then f r else 0) := by simp
        _ = ∑ r : AB, ((if r = (0,0) then 0 else f r) +
            (if r = (0,0) then f r else 0)) := by rw [Finset.sum_add_distrib]
        _ = ∑ r : AB, f r := by
          apply Finset.sum_congr rfl
          intro r _
          split_ifs <;> simp
    have hf : Matrix.trace (fineBranch false X) =
        ∑ r : AB, if r = (0,0) then 0 else f r := by
      simp only [fineBranch, Bool.false_eq_true, if_false, Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro r _
      split_ifs
      · simp
      · exact projector_trace r X
    rw [hf]
    have he : (∑ r : AB, if r = (0,0) then 0 else f r) = Matrix.trace X - f (0,0) :=
      (eq_sub_iff_add_eq).mpr (hs.trans ht)
    rw [he]
    unfold binaryBranch
    rw [luders_branch, Matrix.trace_mul_cycle, binary_bell_projective]
    simp only [binaryBellPOVM, Bool.false_eq_true, if_false, bell_zero_effect,
      Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, f]
  · simp only [fineBranch, if_true, binaryBranch, luders_branch,
      binaryBellPOVM, if_true]

variable {R : Type*} [Fintype R] [DecidableEq R]

def referenceBinaryBranch (b : Bool) (X : CMatrix (R × AB) (R × AB)) :=
  ((1 : CMatrix R R) ⊗ₖ binaryBellPOVM.effect b) * X *
    ((1 : CMatrix R R) ⊗ₖ binaryBellPOVM.effect b)

def referenceFineBranch (b : Bool) (X : CMatrix (R × AB) (R × AB)) :=
  if b then ((1 : CMatrix R R) ⊗ₖ bellPOVM.effect (0,0)) * X *
    ((1 : CMatrix R R) ⊗ₖ bellPOVM.effect (0,0))
  else ∑ r : AB, if r = (0,0) then 0 else
    ((1 : CMatrix R R) ⊗ₖ bellPOVM.effect r) * X *
      ((1 : CMatrix R R) ⊗ₖ bellPOVM.effect r)

private theorem reference_block (A : CMatrix AB AB)
    (X : CMatrix (R × AB) (R × AB)) (r s : R) :
    (((1 : CMatrix R R) ⊗ₖ A) * X * ((1 : CMatrix R R) ⊗ₖ A)).submatrix
        (fun i => (r,i)) (fun j => (s,j)) =
      A * (X.submatrix (fun i => (r,i)) (fun j => (s,j))) * A := by
  ext i j
  simp [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, ite_mul, mul_ite]

private theorem partial_trace_sum {J : Type*} [Fintype J]
    (F : J → CMatrix (R × AB) (R × AB)) :
    partialTraceRight (∑ j, F j) = ∑ j, partialTraceRight (F j) := by
  ext r s
  simp only [partialTraceRight, Matrix.sum_apply]
  exact Finset.sum_comm

/-- Complete terminal Bool+Ref branch equality, including off-diagonal Ref
blocks and null branches. AB is discarded; a later quantum use of AB is
explicitly outside this theorem. Any preceding instrument may supply X. -/
theorem terminal_reference_return (b : Bool)
    (X : CMatrix (R × AB) (R × AB)) :
    partialTraceRight (referenceFineBranch b X) =
      partialTraceRight (referenceBinaryBranch b X) := by
  classical
  ext r s
  let Y : CMatrix AB AB := X.submatrix (fun i => (r,i)) (fun j => (s,j))
  have hb (A : CMatrix AB AB) :
      partialTraceRight (((1 : CMatrix R R) ⊗ₖ A) * X * ((1 : CMatrix R R) ⊗ₖ A)) r s =
        Matrix.trace (A * Y * A) := by
    change Matrix.trace ((((1 : CMatrix R R) ⊗ₖ A) * X *
      ((1 : CMatrix R R) ⊗ₖ A)).submatrix
        (fun i => (r,i)) (fun j => (s,j))) = _
    rw [reference_block]
  have hf : partialTraceRight (referenceFineBranch b X) r s = Matrix.trace (fineBranch b Y) := by
    cases b
    · simp only [referenceFineBranch, Bool.false_eq_true, if_false, partial_trace_sum,
        Matrix.sum_apply, fineBranch, Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs
      · simp [partialTraceRight]
      · exact hb _
    · simpa only [referenceFineBranch, if_true, fineBranch, if_true] using hb (bellPOVM.effect (0,0))
  rw [hf, terminal_trace_return]
  unfold referenceBinaryBranch binaryBranch
  rw [luders_branch]
  exact (hb _).symm

/-- The four full-support exterior coin values in the terminal circuit do
not add exact classical semantic access to a target independent of them.
Here S is the ORIGINAL supported-source set. This assumes arbitrary free
classical handlers; it is not a quantum or bounded-circuit cost theorem. -/
theorem terminal_coin_decoder_iff {X Y D : Type*} (S : Set X)
    (readout : X → Y) (target : X → D) :
    (∃ g : Y × Fin 4 → D, ∀ x ∈ S, ∀ c : Fin 4,
      g (readout x,c) = target x) ↔
    (∃ h : Y → D, ∀ x ∈ S, h (readout x) = target x) := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨fun y => g (y,0), fun x hx => hg x hx 0⟩
  · rintro ⟨h, hh⟩
    exact ⟨fun p => h p.1, fun x hx _ => hh x hx⟩

end SixBirdsBH.Closure.Smoothness.TerminalBellReturn

#print axioms SixBirdsBH.Closure.Smoothness.TerminalBellReturn.binaryBranch
#print axioms SixBirdsBH.Closure.Smoothness.TerminalBellReturn.fineBranch
#print axioms SixBirdsBH.Closure.Smoothness.TerminalBellReturn.referenceBinaryBranch
#print axioms SixBirdsBH.Closure.Smoothness.TerminalBellReturn.referenceFineBranch
#print axioms SixBirdsBH.Closure.Smoothness.TerminalBellReturn.terminal_trace_return
#print axioms SixBirdsBH.Closure.Smoothness.TerminalBellReturn.terminal_reference_return
#print axioms SixBirdsBH.Closure.Smoothness.TerminalBellReturn.terminal_coin_decoder_iff
