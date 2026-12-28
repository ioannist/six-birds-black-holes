import SixBirdsBH.Decoding.NativeOutput.Charts

/-! P61 DRAFT: the real ancillaPrepare channel is named zero preparation under
the explicit wire equivalence, with the full reference retained. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.NativeOutput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Recovery

/-- Output relabeling of every actual Kraus operator commutes with the channel,
including every correlation with an arbitrary untouched reference. -/
theorem kraus_output_reindex_reference {I O O' K R : Type*}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype O'] [DecidableEq O'] [Fintype K] [Fintype R] [DecidableEq R]
    (M : KrausFamily I O K) (N : KrausFamily I O' K) (e : O ≃ O')
    (h : ∀ k o i,N.op k o i=M.op k (e.symm o) i) (ρ : Density (R × I)) :
    (N.withReference R).apply ρ=
      ((M.withReference R).apply ρ).reindex (Equiv.prodCongr (Equiv.refl R) e) := by
  apply density_ext
  ext ⟨r,o⟩ ⟨s,p⟩
  change ((N.withReference R).apply ρ).matrix (r,o) (s,p)=
    ((M.withReference R).apply ρ).matrix (r,e.symm o) (s,e.symm p)
  rw [KrausFamily.withReference_entry,KrausFamily.withReference_entry]
  simp_rw [h]

universe u
variable {W D : Type u} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

theorem zeroWord_pullback_iff {k : ℕ} (e : D ≃ Fin k) (b : Basis (Fin k)) :
    (fun d=>b (e d))=zeroWord D ↔ b=zeroWord (Fin k) := by
  constructor
  · intro h; funext i
    simpa [zeroWord] using congrFun h (e.symm i)
  · rintro rfl; rfl

/-- Actual rectangular preparation operators agree, also at zero ancilla count.
The zero branch is not justified by assuming D inhabited or k positive. -/
theorem native_prepare_operator_aux (k : ℕ) (e : D ≃ Fin k)
    (b : Basis (AncillaWires W k)) (x : Basis W) :
    (ancillaPrepare (W:=W) k).op () b x=
      (appendBasisFamily (sumBasisEquiv W D) (zeroWord D)).op ()
        ((wireBasisEquiv (namedAncillaChartAux k e)).symm b) x := by
  cases k with
  | zero =>
    have hc : (sumBasisEquiv W D) ((wireBasisEquiv (namedAncillaChartAux 0 e)).symm b)=
        (b,zeroWord D) := by
      apply Prod.ext
      · funext w; rfl
      · funext d; exact Fin.elim0 (e d)
    change (1 : CMatrix (Basis W) (Basis W)) b x=
      if (sumBasisEquiv W D) ((wireBasisEquiv (namedAncillaChartAux 0 e)).symm b)=
        (x,zeroWord D) then 1 else 0
    rw [hc]
    simp only [Prod.mk.injEq,and_true,Matrix.one_apply]
  | succ k =>
    change (if ((fun w=>b (.inl w)),(fun i=>b (.inr i)))=(x,zeroWord (Fin (k+1))) then 1 else 0)=
      if ((fun w=>b (.inl w)),(fun d=>b (.inr (e d))))=(x,zeroWord D) then 1 else 0
    have hz := zeroWord_pullback_iff e (fun i=>b (.inr i))
    simp only [Prod.mk.injEq,hz]

def namedPrepare {R : Type*} [Fintype R] [DecidableEq R]
    (ρ : Density (R × Basis W)) : Density (R × Basis (W ⊕ D)) :=
  ((appendBasisFamily (sumBasisEquiv W D) (zeroWord D)).withReference R).apply ρ

theorem native_prepare_reference {R : Type*} [Fintype R] [DecidableEq R]
    (ρ : Density (R × Basis W)) :
    ((ancillaPrepare (W:=W) (Fintype.card D)).withReference R).apply ρ=
      (namedPrepare (D:=D) ρ).reindex
        (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv namedAncillaChart)) := by
  apply kraus_output_reindex_reference
  intro k b x
  cases k
  exact native_prepare_operator_aux (Fintype.card D) (Fintype.equivFin D) b x

/-- Named preparation is literally tensoring the fresh D vacuum, with the
source/reference regrouping made explicit. -/
theorem named_prepare_tensor {R : Type*} [Fintype R] [DecidableEq R]
    (ρ : Density (R × Basis W)) :
    (namedPrepare (D:=D) ρ).reindex (referenceTraceChart R (sumBasisEquiv W D))=
      ρ.tensor (basisState (zeroWord D)) :=
  appendBasisFamily_reference _ _ _

#print axioms native_prepare_operator_aux
#print axioms native_prepare_reference
#print axioms named_prepare_tensor
end SixBirdsBH.Decoding.NativeOutput
