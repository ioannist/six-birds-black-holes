import SixBirdsBH.Access.SinglePatch
import SixBirdsBH.Decoding.TerminalDecoder

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Prediction
variable {W : Type*} [Fintype W] [DecidableEq W] {n : ℕ} (order : W ≃ Fin n)

/-- All preparation gates are executed while every physical wire is active;
subsequent emissions are idle. No inaccessible environment wire is addressed. -/
def firstSchedule (word : List (CliffordGate W)) : LegalSchedule order where
  word t := if h : t.val=0 then word.map (CliffordGate.map
    ⟨fun p => ⟨p,by simp [h]⟩,fun _ _ he => congrArg Subtype.val he⟩) else []

theorem first_schedule_step_zero (word : List (CliffordGate W)) (hn : 0<n) :
    (firstSchedule order word).compiledStep ⟨0,hn⟩=word := by
  let e : W ↪ Hole order 0 :=
    ⟨fun p => ⟨p,Nat.zero_le _⟩,fun _ _ he => congrArg Subtype.val he⟩
  change (word.map (CliffordGate.map e)).map (CliffordGate.map
    ⟨Subtype.val,Subtype.val_injective⟩)=word
  rw [List.map_map]
  have hmap : ∀ g : CliffordGate W,
      (g.map e).map ⟨Subtype.val,Subtype.val_injective⟩=g := by
    intro g
    cases g <;> rfl
  exact (congrArg (fun f => word.map f) (funext hmap)).trans (List.map_id word)

theorem first_schedule_step_later (word : List (CliffordGate W)) (t : Fin n) (ht : t.val≠0) :
    (firstSchedule order word).compiledStep t=[] := by
  simp [LegalSchedule.compiledStep,firstSchedule,ht]

theorem first_schedule_compiled (word : List (CliffordGate W)) (hn : 0<n) :
    (firstSchedule order word).compiled n=word := by
  have hp : ∀ t : ℕ,1≤t → t≤n → (firstSchedule order word).compiled t=word := by
    intro t
    induction t with
    | zero => intro ht; omega
    | succ t ih =>
      intro ht htn
      by_cases hz : t=0
      · subst t
        simp only [LegalSchedule.compiled,dif_pos hn,List.nil_append]
        exact first_schedule_step_zero order word hn
      · have htn' : t<n := by omega
        rw [LegalSchedule.compiled,dif_pos htn',ih (by omega) (by omega),
          first_schedule_step_later order word ⟨t,htn'⟩ hz,List.append_nil]
  exact hp n (by omega) le_rfl

/-- Actual terminal radiation of the legal source with its empty external
register removed only through the previously proved terminal chart. -/
def zeroPreparedRadiation (word : List (CliffordGate W)) : Density (Basis W) :=
  (((firstSchedule order word).atCut
    ((basisState (zeroWord W)).tensor (basisState (zeroWord (Fin 0)))) n).marginalRight).reindex
      (wireBasisEquiv (terminalRadiation order))

theorem zero_prepared_radiation_return (word : List (CliffordGate W)) (hn : 0<n) :
    zeroPreparedRadiation order word=circuitZeroDensity word := by
  unfold zeroPreparedRadiation LegalSchedule.atCut
  rw [terminal_radiation_density]
  have hm : (firstSchedule order word).cumulative n=cliffordCircuitMatrix word := by
    rw [← LegalSchedule.compiled_matrix,first_schedule_compiled order word hn]
  rw [LegalSchedule.state_physical_marginal,density_tensor_marginal]
  apply density_ext
  change (firstSchedule order word).cumulative n * (basisState (zeroWord W)).matrix *
    ((firstSchedule order word).cumulative n)ᴴ = _
  rw [hm]
  rfl

/-- Removing empty formation/spectator tags is only a wire renaming. -/
def diaryOnlyWire (W : Type*) : ClassicalWires W (Fin 0) (Fin 0) ≃ W where
  toFun := Sum.elim id (Sum.elim Fin.elim0 Fin.elim0)
  invFun := Sum.inl
  left_inv p := by rcases p with p | p; rfl; rcases p with p | p <;> exact Fin.elim0 p
  right_inv _ := rfl

/-- A concrete original classical-catalog source, using only zero diary input
and a legal preparation schedule. No arbitrary density is installed as input. -/
def catalogPreparedRadiation (word : List (CliffordGate W)) : Density (Basis W) :=
  (terminalClassicalRadiation
    (firstSchedule ((diaryOnlyWire W).trans order)
      (word.map (CliffordGate.map (diaryOnlyWire W).symm.toEmbedding)))
    (fun _ => false) (fun _ => false)).reindex (wireBasisEquiv (diaryOnlyWire W))

theorem catalog_prepared_radiation_return (word : List (CliffordGate W)) (hn : 0<n) :
    catalogPreparedRadiation order word=circuitZeroDensity word := by
  let e := diaryOnlyWire W
  have hi : classicalScheduleInitial (Z:=Fin 0) (fun _ : W => false) (fun _ : Fin 0 => false)=
      (basisState (zeroWord (ClassicalWires W (Fin 0) (Fin 0)))).tensor
        (basisState (zeroWord (Fin 0))) := by
    unfold classicalScheduleInitial classicalConditioned
    congr 2
    funext p
    rcases p with p | p
    · rfl
    · rcases p with p | p <;> exact Fin.elim0 p
  unfold catalogPreparedRadiation terminalClassicalRadiation
  rw [hi]
  change (zeroPreparedRadiation (e.trans order) (word.map (CliffordGate.map e.symm.toEmbedding))).reindex
    (wireBasisEquiv e)=_
  rw [zero_prepared_radiation_return _ _ hn,circuitZeroDensity_map]
  change ((circuitZeroDensity word).reindex (wireBasisEquiv e).symm).reindex (wireBasisEquiv e)=_
  exact density_reindex_symm _ (wireBasisEquiv e).symm

/-- Every constructed Clifford preparation is reached by an original legal
catalog source. This theorem does not assert one schedule works for all states. -/
theorem prepared_original_source (ρ : Density (Basis W)) (hρ : HasCliffordPreparation ρ) (hn : 0<n) :
    ∃ word : List (CliffordGate W),catalogPreparedRadiation order word=ρ := by
  obtain ⟨word,hw⟩ := hρ
  exact ⟨word,(catalog_prepared_radiation_return order word hn).trans hw⟩

end SixBirdsBH.Access
