import SixBirdsBH.Decoding.RuntimeOutput.Prepare

noncomputable section
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.RuntimeOutput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.NativeOutput SixBirdsBH.Decoding.MultiAncilla
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart
open SixBirdsBH.Decoding.RuntimeInput
variable {P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]

/-- Keep the entire original E and the paid output, discard ALL original physical. -/
def fullOutputChart : Basis ((P ⊕ E) ⊕ Unit) ≃ ((Basis E × Basis (Fin 1)) × Basis P) where
  toFun x := ((fun e=>x (.inl (.inr e)),fun _=>x (.inr ())),fun p=>x (.inl (.inl p)))
  invFun x := Sum.elim (Sum.elim x.2 x.1.1) (fun _=>x.1.2 0)
  left_inv x := by
    funext w;rcases w with (p|e)|u
    · rfl
    · rfl
    · cases u;rfl
  right_inv x := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext d;have hd:d=0:=Subsingleton.elim _ _;subst d;rfl
    · rfl

/-- Actual trace-factor diagram on EVERY complex matrix, including offdiagonal blocks. -/
theorem full_output_factor_matrix (A : Finset P)
    (M : CMatrix (Basis ((P ⊕ E) ⊕ Unit)) _) :
    partialTraceRight (relocate (fullOutputChart (P:=P) (E:=E)) M)=
      partialTraceRight
        (relocate (referenceTraceChart (Basis E) (namedOutputChart (W:=Selected A) (D:=Fin 1)))
          (partialTraceRight (relocate (fullAccessChart A) M))) := by
  ext ⟨e,d⟩ ⟨f,c⟩
  let g : Basis P→ℂ := fun p=>
    M ((fullOutputChart (P:=P) (E:=E)).symm ((e,d),p))
      ((fullOutputChart (P:=P) (E:=E)).symm ((f,c),p))
  change (∑p : Basis P,g p)=∑a : Basis (Selected A),∑u : Basis (Unselected A),
    g ((physicalSelectionChart A).symm (a,u))
  simpa only [Fintype.sum_prod_type] using
    ((physicalSelectionChart A).symm.sum_comp g).symm

theorem full_output_factor (A : Finset P) (σ : Density (Basis ((P ⊕ E) ⊕ Unit))) :
    (σ.reindex (fullOutputChart (P:=P) (E:=E))).marginalRight=
      ((((σ.reindex (fullAccessChart A)).marginalRight).reindex
        (referenceTraceChart (Basis E) (namedOutputChart (W:=Selected A) (D:=Fin 1))))).marginalRight := by
  apply density_ext
  exact full_output_factor_matrix A σ.matrix

/-- The actual SAME native CPTP code family, no correctness or desired-output premise. -/
theorem actual_full_output (A : Finset P)
    (word : List (CliffordGate (Selected A ⊕ Unit)))
    (ρ : Density (Basis P × Basis E)) :
    ((fullDecoded A word ρ).reindex (fullOutputChart (P:=P) (E:=E))).marginalRight=
      actualNativeReferenceOutput (liftPairWord (0 : Fin 1) word) (jointAccess A ρ) := by
  rw [full_output_factor A,full_evolved,actualNativeReferenceOutput_eq_named,named_output_trace]

#print axioms full_output_factor_matrix
#print axioms full_output_factor
#print axioms actual_full_output
end SixBirdsBH.Decoding.RuntimeOutput
