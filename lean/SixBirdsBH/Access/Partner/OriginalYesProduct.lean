import SixBirdsBH.Access.Partner.SourceBlocks

/-! Canonical actual physical-source YES product, /root/named_native_review.
The construction was checked before adoption.
The actual formation-averaged original source has A independently I/2.
A is formation, B outgoing, CD early. No conditioned-formation disclosure.
The target branch and its CD partial trace remain UNNORMALIZED.
This is a full complex matrix identity, uniform over both original d.
It supplies no original JD recognition, all-time family or new runtime claim. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3OriginalYesProduct
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory

/-- Trace ONLY AB; keep every off-diagonal CD entry. -/
def traceAB (P : CMatrix Quad Quad) : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fun z w => ∑ a : Qubit × Qubit,P (a,z) (a,w)

def yesEffect : CMatrix Quad Quad :=
  bellPOVM.effect (0,0) ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))

def targetSource (d : Bool) (t : Qubit) : CMatrix Quad Quad :=
  globalTarget t*(preparedPhysical d).matrix*globalTarget t

def earlyTargetSource (d : Bool) (t : Qubit) := traceAB (targetSource d t)

private def ProductLaw (P : CMatrix Quad Quad) : Prop :=
  yesEffect*P*yesEffect=(1/4 : ℂ) • (bellPOVM.effect (0,0) ⊗ₖ traceAB P)

private theorem traceAB_smul (c : ℂ) (P : CMatrix Quad Quad) :
    traceAB (c • P)=c • traceAB P := by
  ext z w
  simp [traceAB,Matrix.smul_apply,Finset.mul_sum]

private theorem traceAB_sum {S : Type*} [Fintype S] (P : S → CMatrix Quad Quad) :
    traceAB (∑ s,P s)=∑ s,traceAB (P s) := by
  ext z w
  simp only [traceAB,Matrix.sum_apply]
  exact Finset.sum_comm

private theorem bell_tensor_sum {S : Type*} [Fintype S]
    (P : S → CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
    bellPOVM.effect (0,0) ⊗ₖ (∑ s,P s)=
      ∑ s,bellPOVM.effect (0,0) ⊗ₖ P s := by
  ext i j
  simp [Matrix.kronecker_apply,Matrix.sum_apply,Finset.mul_sum]

private theorem product_smul (c : ℂ) (P : CMatrix Quad Quad)
    (h : ProductLaw P) : ProductLaw (c • P) := by
  unfold ProductLaw at *
  rw [Matrix.mul_smul,Matrix.smul_mul,h,traceAB_smul,Matrix.kronecker_smul]
  simp only [smul_smul]
  congr 1
  ring

private theorem product_sum {S : Type*} [Fintype S] (P : S → CMatrix Quad Quad)
    (h : ∀ s,ProductLaw (P s)) : ProductLaw (∑ s,P s) := by
  unfold ProductLaw at *
  rw [Matrix.mul_sum]
  simp only [Matrix.sum_mul]
  rw [traceAB_sum,bell_tensor_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun s _ => h s)

/-- Bell contraction of an arbitrary outgoing operator, not only a Pauli. -/
private theorem bell_formation_sandwich (B : CMatrix Qubit Qubit) :
    bellPOVM.effect (0,0)*((1 : CMatrix Qubit Qubit) ⊗ₖ B)*
        bellPOVM.effect (0,0)=(Matrix.trace B/2) • bellPOVM.effect (0,0) := by
  simp only [bell_zero_effect]
  ext ⟨a,b⟩ ⟨c,e⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    norm_num [bell_density_entry,Matrix.mul_apply,Matrix.kronecker_apply,
      Matrix.one_apply,Matrix.smul_apply,Matrix.trace,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Qubit] <;> ring

private theorem formation_tensor_trace (B : CMatrix Qubit Qubit)
    (C : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
    traceAB (((1 : CMatrix Qubit Qubit) ⊗ₖ B) ⊗ₖ C)=
      (2*Matrix.trace B) • C := by
  ext z w
  norm_num [traceAB,Matrix.kronecker_apply,Matrix.one_apply,Matrix.smul_apply,
    Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]
  ring

private theorem formation_tensor_product (B : CMatrix Qubit Qubit)
    (C : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
    ProductLaw (((1 : CMatrix Qubit Qubit) ⊗ₖ B) ⊗ₖ C) := by
  unfold ProductLaw yesEffect
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,bell_formation_sandwich,formation_tensor_trace]
  simp only [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]
  congr 1
  ring

/-- Every ACTUAL signed source term has the formation identity factor.
A target operation changes only its CD operator; no factorization is supplied. -/
private theorem targeted_output_product (t : Qubit) (m : Fin 8) :
    ProductLaw (globalTarget t*relocate physicalChart (outputPauli m).matrix*
      globalTarget t) := by
  rw [output_pauli_factor,Matrix.mul_smul,Matrix.smul_mul]
  apply product_smul
  change ProductLaw (((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ
    partnerPOVM.effect t)*
      (((1 : CMatrix Qubit Qubit) ⊗ₖ qubitPauli (inputBit m 0) (inputBit m 1)) ⊗ₖ
        (qubitPauli (inputBit m 1) (Bool.xor (inputBit m 0) (inputBit m 2)) ⊗ₖ
          qubitPauli (inputBit m 1) (inputBit m 2)))*
    ((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ partnerPOVM.effect t))
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]
  exact formation_tensor_product _ _

/-- The requested actual original-source product, retaining ALL CD matrix entries.
The factor 1/4 is a Born weight, not normalization of the target source. -/
theorem original_target_yes_product (d : Bool) (t : Qubit) :
    yesEffect*targetSource d t*yesEffect=
      (1/4 : ℂ) • (bellPOVM.effect (0,0) ⊗ₖ earlyTargetSource d t) := by
  change ProductLaw (targetSource d t)
  unfold targetSource
  rw [original_source_pauli_expansion,relocate_smul,relocate_sum]
  simp only [relocate_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sum,Matrix.sum_mul]
  apply product_smul
  apply product_sum
  intro m
  apply product_smul
  exact targeted_output_product t m

/-- Literal original cut2 physical marginal, with the hidden formation purifier
traced by the existing original_physical_return theorem, never supplied anew. -/
theorem original_cut2_yes_product (d : Bool) (t : Qubit) :
    let P := globalTarget t*
      (((originalFull d 2).marginalRight).reindex physicalChart).matrix*globalTarget t
    yesEffect*P*yesEffect=(1/4 : ℂ) • (bellPOVM.effect (0,0) ⊗ₖ traceAB P) := by
  dsimp only
  rw [original_physical_return d 2 (by decide)]
  exact original_target_yes_product d t

end SixBirdsBH.P3OriginalYesProduct
