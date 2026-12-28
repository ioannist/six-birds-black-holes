import SixBirdsBH.Decoding.RuntimeInput.Transport
import SixBirdsBH.Decoding.LiteralNative.Return
import SixBirdsBH.Evaporation.GeometricFrontier.Original5

noncomputable section
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.RuntimeInput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart
open SixBirdsBH.Evaporation.GeometricFrontier
variable {W V E : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]

/-- Append the one paid zero fresh AFTER all original physical/environment wires. -/
def freshSource (ρ : Density (Basis W × Basis E)) : Density (Basis ((W ⊕ E) ⊕ Unit)) :=
  (((ρ.reindex (sumBasisEquiv W E).symm).tensor (basisState (zeroWord Unit))).reindex
    (sumBasisEquiv (W ⊕ E) Unit).symm)

def fullInputOrder (e : W ≃ V) : ((W ⊕ E) ⊕ Unit) ≃ ((V ⊕ E) ⊕ Unit) :=
  Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl E)) (Equiv.refl Unit)

theorem fresh_source_transport (e : W ≃ V) (ρ : Density (Basis W × Basis E)) :
    (freshSource ρ).reindex (wireBasisEquiv (fullInputOrder (E:=E) e))=
      freshSource (ρ.reindex (Equiv.prodCongr (wireBasisEquiv e) (Equiv.refl (Basis E)))) := by
  apply density_ext
  ext i j
  rfl

def fullSelectedEmbedding (A : Finset W) : Selected A ⊕ Unit ↪ ((W ⊕ E) ⊕ Unit) where
  toFun := Sum.elim (fun a=>.inl (.inl a.val)) Sum.inr
  inj' := by
    intro a b h
    cases a <;> cases b <;> simp_all

def fullSelectedWord (A : Finset W) (word : List (CliffordGate (Selected A ⊕ Unit))) :=
  word.map (CliffordGate.map (fullSelectedEmbedding (E:=E) A))

/-- Every gate and every column: selected original syntax is the runtime syntax. -/
theorem full_selected_word_transport {n : ℕ} (e : W ≃ Fin n) (A : Finset W)
    (word : List (CliffordGate (Selected A ⊕ Unit))) :
    (fullSelectedWord (E:=E) A word).map
      (CliffordGate.map (fullInputOrder (E:=E) e).toEmbedding)=
    runtimeWord (E:=E) (mappedSet e A)
      (word.map (CliffordGate.map
        (Equiv.sumCongr (selectedRelabel e A) (Equiv.refl Unit)).toEmbedding)) := by
  rw [runtimeWord_literal]
  simp only [fullSelectedWord,List.map_map]
  congr 1
  funext g
  cases g with
  | single g q => cases q <;> rfl
  | cx q r h => cases q <;> cases r <;> rfl

def fullDecoded (A : Finset W) (word : List (CliffordGate (Selected A ⊕ Unit)))
    (ρ : Density (Basis W × Basis E)) :=
  (freshSource ρ).encode (cliffordCircuitMatrix (fullSelectedWord (E:=E) A word))
    (cliffordCircuit_isClifford _).1

theorem full_decoded_transport {n : ℕ} (e : W ≃ Fin n) (A : Finset W)
    (word : List (CliffordGate (Selected A ⊕ Unit)))
    (ρ : Density (Basis W × Basis E)) :
    (fullDecoded A word ρ).reindex (wireBasisEquiv (fullInputOrder (E:=E) e))=
    (freshSource (ρ.reindex (Equiv.prodCongr (wireBasisEquiv e) (Equiv.refl (Basis E))))).encode
      (cliffordCircuitMatrix (runtimeWord (E:=E) (mappedSet e A)
        (word.map (CliffordGate.map
          (Equiv.sumCongr (selectedRelabel e A) (Equiv.refl Unit)).toEmbedding))))
      (cliffordCircuit_isClifford _).1 := by
  unfold fullDecoded
  rw [density_reindex_encode,fresh_source_transport]
  have h := cliffordWord_map_equiv (fullInputOrder (E:=E) e) (fullSelectedWord (E:=E) A word)
  rw [full_selected_word_transport] at h
  apply density_ext
  change _*_*_=_*_*_
  rw [h]

/-- Current original radiation, not the final frontier or an entropy-only chart. -/
theorem original5_access (c : EvaporationClock 5) (J : Finset OriginalP5) :
    mappedSet originalOrder5 (accessSet (order:=originalOrder5) c J)=
      radiationSet (order:=Equiv.refl (Fin 5)) c ∪ mappedSet originalOrder5 J := by
  ext q
  simp [mappedSet_mem,accessSet,radiationSet]

theorem original5_selected_source (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5)
    (ρ : Density (Basis OriginalP5 × Basis E)) :
    selectedDensity (mappedSet originalOrder5 (accessSet (order:=originalOrder5) c J))
      ((S.state ρ c.val).reindex (originalNumericChart5 E))=
    (scheduleAccessDensity S ρ c J).reindex
      (wireBasisEquiv (selectedRelabel originalOrder5 (accessSet (order:=originalOrder5) c J))) :=
  selected_density_transport originalOrder5 _ _

/-- Literal local numerical axis equals the physical signed axis, phase included. -/
theorem original5_signed_axis (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (b : Bool) (s : BinaryLabel OriginalP5) :
    (suppliedAccess (S.compiled c.val) (accessSet (order:=originalOrder5) c J) b 0 s).relabel
      (originalLocalChart originalOrder5 (accessSet (order:=originalOrder5) c J))=
    compressedPauli (mappedSet originalOrder5 (accessSet (order:=originalOrder5) c J))
      (accessPauli (mappedSet originalOrder5 (accessSet (order:=originalOrder5) c J))
        ((suppliedPhysical (S.compiled c.val) b 0 s).relabel originalOrder5)) := by
  rw [access_pauli_transport]
  rfl

/-- Actual full original-source decoder evolution, with Ref/E_F unchanged by the chart. -/
theorem original5_source_runtime (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5)
    (word : List (CliffordGate (Selected (accessSet (order:=originalOrder5) c J) ⊕ Unit)))
    (ρ : Density (Basis OriginalP5 × Basis E)) :
    (fullDecoded (accessSet (order:=originalOrder5) c J) word (S.state ρ c.val)).reindex
      (wireBasisEquiv (fullInputOrder (E:=E) originalOrder5))=
    (freshSource ((S.state ρ c.val).reindex (originalNumericChart5 E))).encode
      (cliffordCircuitMatrix (runtimeWord (E:=E)
        (mappedSet originalOrder5 (accessSet (order:=originalOrder5) c J))
        (word.map (CliffordGate.map (Equiv.sumCongr
          (selectedRelabel originalOrder5 (accessSet (order:=originalOrder5) c J))
          (Equiv.refl Unit)).toEmbedding)))) (cliffordCircuit_isClifford _).1 :=
  full_decoded_transport originalOrder5 _ word _

/-- The same actual original native quantum code uses the ascending numerical list. -/
theorem original5_native_quantum (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (sX sZ : BinaryLabel OriginalP5)
    (hsX:sX∈blankLabels) (hsZ:sZ∈blankLabels)
    (hpX:(suppliedPhysical (S.compiled c.val) false 0 sX).binary∈supportedOn (accessSet (order:=originalOrder5) c J))
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈supportedOn (accessSet (order:=originalOrder5) c J)) :
    QuantumExactSuccess (referenceAccess (coherentScheduleState S c J))
      (SixBirdsBH.Decoding.NativeOutput.nativeOutputCode
        (suppliedQuantumWord S c J sX sZ
          (originalAscending originalOrder5 (accessSet (order:=originalOrder5) c J)))) :=
  supplied_quantum_exact S c J sX sZ hsX hsZ hpX hpZ _
    (originalAscending_nodup _ _) (originalAscending_complete _ _)

theorem original5_native_classical (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (sZ : BinaryLabel OriginalP5) (hsZ:sZ∈blankLabels)
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈supportedOn (accessSet (order:=originalOrder5) c J))
    (diary : OriginalD5→Bool) (formation : OriginalF5→Bool) :
    SixBirdsBH.Decoding.codeReadout
      (SixBirdsBH.Decoding.NativeClassicalOutput.nativeClassicalCode
        (suppliedClassicalWord S c J sZ
          (originalAscending originalOrder5 (accessSet (order:=originalOrder5) c J))))
      (classicalAccessDensity S c J diary formation)=FiniteLaw.point diary :=
  supplied_classical_return S c J sZ hsZ hpZ _
    (originalAscending_nodup _ _) (originalAscending_complete _ _) diary formation

#print axioms fresh_source_transport
#print axioms full_selected_word_transport
#print axioms full_decoded_transport
#print axioms original5_access
#print axioms original5_selected_source
#print axioms original5_signed_axis
#print axioms original5_source_runtime
#print axioms original5_native_quantum
#print axioms original5_native_classical
end SixBirdsBH.Decoding.RuntimeInput
