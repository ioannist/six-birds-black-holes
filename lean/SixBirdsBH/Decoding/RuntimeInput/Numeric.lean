import SixBirdsBH.Decoding.RuntimeInput.Join

noncomputable section
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.RuntimeInput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart
open SixBirdsBH.Evaporation.GeometricFrontier

variable {E : Type} [Fintype E] [DecidableEq E] {e : ℕ}
/-- Explicit original environment order; no Fintype enumeration assumption. -/
def original5RuntimeChart (theta : E ≃ Fin e) :
    ((OriginalP5 ⊕ E) ⊕ Unit) ≃ Fin (5+e+1) :=
  (Equiv.sumCongr (Equiv.sumCongr originalOrder5 theta) (Equiv.refl Unit)).trans
    (runtimeNumericChart 5 e)

def original5LocalNumeric (A : Finset OriginalP5) :
    (Selected A ⊕ Unit) ≃ Fin ((mappedSet originalOrder5 A).card+1) :=
  (Equiv.sumCongr (selectedRelabel originalOrder5 A) (Equiv.refl Unit)).trans
    (selectedNumericChart (mappedSet originalOrder5 A))

theorem original5_runtime_wire (theta : E ≃ Fin e) (A : Finset OriginalP5)
    (q : Selected A ⊕ Unit) :
    numericRuntimeEmbedding (mappedSet originalOrder5 A) e (original5LocalNumeric A q)=
      original5RuntimeChart theta (fullSelectedEmbedding (E:=E) A q) := by
  simp only [original5LocalNumeric,numericRuntimeEmbedding,Equiv.trans_apply,
    Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.symm_apply_apply]
  cases q <;> rfl

theorem original5_runtime_roles (theta : E ≃ Fin e) :
    (∀q : OriginalP5,(original5RuntimeChart theta (.inl (.inl q))).val=(originalOrder5 q).val) ∧
    (∀r : E,(original5RuntimeChart theta (.inl (.inr r))).val=5+(theta r).val) ∧
    (original5RuntimeChart theta (.inr ())).val=5+e := by
  exact ⟨fun _=>rfl,fun _=>rfl,rfl⟩

/-- SAME original word, compressed numeric local word, and whole numeric runtime. -/
theorem original5_full_numeric_word (theta : E ≃ Fin e) (A : Finset OriginalP5)
    (word : List (CliffordGate (Selected A ⊕ Unit))) :
    (fullSelectedWord (E:=E) A word).map
      (CliffordGate.map (original5RuntimeChart theta).toEmbedding)=
    numericRuntimeWord (mappedSet originalOrder5 A) e
      (word.map (CliffordGate.map (original5LocalNumeric A).toEmbedding)) := by
  simp only [fullSelectedWord,numericRuntimeWord,List.map_map]
  congr 1
  funext g
  cases g with
  | single g q =>
    simp only [Function.comp_apply,CliffordGate.map,Equiv.coe_toEmbedding]
    simp only [original5_runtime_wire theta A q]
  | cx q r h =>
    simp only [Function.comp_apply,CliffordGate.map,Equiv.coe_toEmbedding]
    simp only [original5_runtime_wire theta A q,original5_runtime_wire theta A r]

theorem original5_fresh_numeric (theta : E ≃ Fin e)
    (ρ : Density (Basis OriginalP5 × Basis E)) :
    (freshSource ρ).reindex (wireBasisEquiv (original5RuntimeChart theta))=
      (freshSource (ρ.reindex (Equiv.prodCongr (wireBasisEquiv originalOrder5)
        (wireBasisEquiv theta)))).reindex (wireBasisEquiv (runtimeNumericChart 5 e)) := by
  apply density_ext
  ext i j
  rfl

/-- Actual original schedule/source input to the literal numeric runtime decoder. -/
theorem original5_numeric_runtime (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5) (theta : E ≃ Fin e)
    (word : List (CliffordGate (Selected (accessSet (order:=originalOrder5) c J) ⊕ Unit)))
    (ρ : Density (Basis OriginalP5 × Basis E)) :
    (fullDecoded (accessSet (order:=originalOrder5) c J) word (S.state ρ c.val)).reindex
      (wireBasisEquiv (original5RuntimeChart theta))=
    ((freshSource ((S.state ρ c.val).reindex
      (Equiv.prodCongr (wireBasisEquiv originalOrder5) (wireBasisEquiv theta)))).reindex
      (wireBasisEquiv (runtimeNumericChart 5 e))).encode
      (cliffordCircuitMatrix (numericRuntimeWord
        (mappedSet originalOrder5 (accessSet (order:=originalOrder5) c J)) e
        (word.map (CliffordGate.map
          (original5LocalNumeric (accessSet (order:=originalOrder5) c J)).toEmbedding))))
      (cliffordCircuit_isClifford _).1 := by
  unfold fullDecoded
  rw [density_reindex_encode,original5_fresh_numeric]
  have h := cliffordWord_map_equiv (original5RuntimeChart theta)
    (fullSelectedWord (E:=E) (accessSet (order:=originalOrder5) c J) word)
  rw [original5_full_numeric_word] at h
  apply density_ext
  change _*_*_=_*_*_
  rw [h]

/-- Actual four source environment charts: no Ref/E_F alias and fresh last. -/
theorem original5_quantum_environment_roles :
    (original5RuntimeChart (finSumFinEquiv : OriginalD5 ⊕ OriginalF5 ≃ Fin 2)
      (.inl (.inr (.inl 0)))).val=5 ∧
    (original5RuntimeChart (finSumFinEquiv : OriginalD5 ⊕ OriginalF5 ≃ Fin 2)
      (.inl (.inr (.inr 0)))).val=6 ∧
    (original5RuntimeChart (finSumFinEquiv : OriginalD5 ⊕ OriginalF5 ≃ Fin 2)
      (.inr ())).val=7 := by
  exact ⟨rfl,rfl,rfl⟩

#print axioms original5_runtime_wire
#print axioms original5_runtime_roles
#print axioms original5_full_numeric_word
#print axioms original5_fresh_numeric
#print axioms original5_numeric_runtime
#print axioms original5_quantum_environment_roles
end SixBirdsBH.Decoding.RuntimeInput
