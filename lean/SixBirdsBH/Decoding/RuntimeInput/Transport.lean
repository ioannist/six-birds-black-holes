import SixBirdsBH.Decoding.LiteralChart.Numeric
import SixBirdsBH.Recovery.AccessCarrier

noncomputable section
set_option maxHeartbeats 1800000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.RuntimeInput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart
variable {W V E : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]

def mappedSet (e : W ≃ V) (A : Finset W) : Finset V := A.map e.toEmbedding

@[simp] theorem mappedSet_mem (e : W ≃ V) (A : Finset W) (v : V) :
    v∈mappedSet e A ↔ e.symm v∈A := by
  simp only [mappedSet,Finset.mem_map,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨w,hw,rfl⟩;simpa using hw
  · intro h;exact ⟨e.symm v,h,e.apply_symm_apply v⟩

def selectedRelabel (e : W ≃ V) (A : Finset W) : Selected A ≃ Selected (mappedSet e A) where
  toFun a := ⟨e a.val,by simpa using a.property⟩
  invFun b := ⟨e.symm b.val,(mappedSet_mem e A b.val).mp b.property⟩
  left_inv a := by apply Subtype.ext;exact e.symm_apply_apply _
  right_inv b := by apply Subtype.ext;exact e.apply_symm_apply _

def unselectedRelabel (e : W ≃ V) (A : Finset W) : Unselected A ≃ Unselected (mappedSet e A) where
  toFun a := ⟨e a.val,by simpa using a.property⟩
  invFun b := ⟨e.symm b.val,by simpa using b.property⟩
  left_inv a := by apply Subtype.ext;exact e.symm_apply_apply _
  right_inv b := by apply Subtype.ext;exact e.apply_symm_apply _

/-- Same selected source and same entire original external carrier. -/
theorem access_chart_diagram (e : W ≃ V) (A : Finset W) :
    (Equiv.prodCongr (wireBasisEquiv e) (Equiv.refl (Basis E))).trans
      (accessChart (E:=E) (mappedSet e A))=
    (accessChart (E:=E) A).trans
      (Equiv.prodCongr (wireBasisEquiv (selectedRelabel e A))
        (Equiv.prodCongr (wireBasisEquiv (unselectedRelabel e A)) (Equiv.refl (Basis E)))) := by
  apply Equiv.ext
  intro p
  rfl

theorem selected_density_transport (e : W ≃ V) (A : Finset W)
    (ρ : Density (Basis W × Basis E)) :
    selectedDensity (mappedSet e A)
      (ρ.reindex (Equiv.prodCongr (wireBasisEquiv e) (Equiv.refl (Basis E))))=
      (selectedDensity A ρ).reindex (wireBasisEquiv (selectedRelabel e A)) := by
  unfold selectedDensity
  rw [density_reindex_trans,access_chart_diagram,←density_reindex_trans,
    density_marginal_reindex_prod]

theorem access_pauli_transport (e : W ≃ V) (A : Finset W) (p : Pauli W) :
    accessPauli (mappedSet e A) (p.relabel e)=
      (accessPauli A p).relabel (selectedRelabel e A) := by
  apply Pauli.ext_labels
  · rfl
  · intro q;rfl
  · intro q;rfl

variable {n : ℕ}

def originalLocalChart (e : W ≃ Fin n) (A : Finset W) :
    Selected A ≃ Fin (mappedSet e A).card :=
  (selectedRelabel e A).trans (selectedOrder (mappedSet e A)).symm

def originalAscending (e : W ≃ Fin n) (A : Finset W) : List (Selected A) :=
  (List.finRange (mappedSet e A).card).map (originalLocalChart e A).symm

theorem originalAscending_nodup (e : W ≃ Fin n) (A : Finset W) :
    (originalAscending e A).Nodup :=
  (List.nodup_finRange _).map (originalLocalChart e A).symm.injective

theorem originalAscending_complete (e : W ≃ Fin n) (A : Finset W) :
    (originalAscending e A).toFinset=Finset.univ := by
  ext a
  simp only [List.mem_toFinset,originalAscending,List.mem_map,Finset.mem_univ,iff_true]
  exact ⟨originalLocalChart e A a,by simp,by simp⟩

theorem originalAscending_numeric (e : W ≃ Fin n) (A : Finset W) :
    (originalAscending e A).map (selectedRelabel e A)=ascendingSelected (mappedSet e A) := by
  simp only [originalAscending,ascendingSelected,originalLocalChart,List.map_map]
  congr 1
  funext i
  simp

theorem originalLocal_pauli (e : W ≃ Fin n) (A : Finset W) (p : Pauli (Selected A)) :
    p.relabel (originalLocalChart e A)=
      compressedPauli (mappedSet e A) (p.relabel (selectedRelabel e A)) := by
  rfl

theorem originalCP_numeric (e : W ≃ Fin n) (A : Finset W) (p : Pauli (Selected A)) :
    (orderedCP p (originalAscending e A)).map
      (CliffordGate.map (Equiv.sumCongr (originalLocalChart e A) (Equiv.refl Unit)).toEmbedding)=
      orderedCP (p.relabel (originalLocalChart e A)) (List.finRange (mappedSet e A).card) := by
  rw [orderedCP_map]
  congr 1
  simp [originalAscending,List.map_map,Function.comp_def]

theorem originalKickback_numeric (e : W ≃ Fin n) (A : Finset W) (p : Pauli (Selected A)) :
    (orderedKickback p (originalAscending e A)).map
      (CliffordGate.map (Equiv.sumCongr (originalLocalChart e A) (Equiv.refl Unit)).toEmbedding)=
      orderedKickback (p.relabel (originalLocalChart e A)) (List.finRange (mappedSet e A).card) := by
  rw [orderedKickback_map]
  congr 1
  simp [originalAscending,List.map_map,Function.comp_def]

theorem originalSwap_numeric (e : W ≃ Fin n) (A : Finset W) (p q : Pauli (Selected A)) :
    (orderedSwap p q (originalAscending e A)).map
      (CliffordGate.map (Equiv.sumCongr (originalLocalChart e A) (Equiv.refl Unit)).toEmbedding)=
      orderedSwap (p.relabel (originalLocalChart e A)) (q.relabel (originalLocalChart e A))
        (List.finRange (mappedSet e A).card) := by
  rw [orderedSwap_map]
  congr 1
  simp [originalAscending,List.map_map,Function.comp_def]

#print axioms mappedSet_mem
#print axioms access_chart_diagram
#print axioms selected_density_transport
#print axioms access_pauli_transport
#print axioms originalAscending_nodup
#print axioms originalAscending_complete
#print axioms originalAscending_numeric
#print axioms originalLocal_pauli
#print axioms originalCP_numeric
#print axioms originalKickback_numeric
#print axioms originalSwap_numeric
end SixBirdsBH.Decoding.RuntimeInput
