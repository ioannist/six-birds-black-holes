import SixBirdsBH.Horizon.OneHot

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Horizon
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access SixBirdsBH.Architecture
variable {K S : Type*} [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]

/-- Sector wires leave first; every unknown diary wire remains in the hole
until all sectors have been emitted. This order is independent of h. -/
def sectorEmissionOrder : (K ⊕ S) ≃ Fin (Fintype.card S+Fintype.card K) :=
  (Equiv.sumComm K S).trans
    ((Equiv.sumCongr (Fintype.equivFin S) (Fintype.equivFin K)).trans finSumFinEquiv)

theorem sector_order_diary (k : K) :
    (sectorEmissionOrder (K:=K) (S:=S) (.inl k)).val=
      Fintype.card S+(Fintype.equivFin K k).val := rfl
theorem sector_order_sector (s : S) :
    (sectorEmissionOrder (K:=K) (S:=S) (.inr s)).val=(Fintype.equivFin S s).val := rfl

def sectorRadiationWire : Radiation (sectorEmissionOrder (K:=K) (S:=S)) (Fintype.card S) ≃ S where
  toFun p := by
    rcases p with ⟨p,hp⟩
    cases p with
    | inl k => rw [sector_order_diary] at hp; omega
    | inr s => exact s
  invFun s := ⟨.inr s,(Fintype.equivFin S s).isLt⟩
  left_inv p := by
    rcases p with ⟨p,hp⟩
    cases p with
    | inl k => rw [sector_order_diary] at hp; omega
    | inr s => rfl
  right_inv _ := rfl

def oneHotBasis {T : Type*} [DecidableEq T] (h : T) : Basis T :=
  fun t => if t=h then 1 else 0

theorem one_hot_basis_injective {T : Type*} [DecidableEq T] : Function.Injective (oneHotBasis (T:=T)) := by
  intro h j he
  by_contra hn
  have hh := congrFun he h
  simp [oneHotBasis,hn] at hh

def sectorInitial (h : K) : Density (Basis (K ⊕ S) × Basis (Fin 0)) :=
  (basisState (sourceBit (S:=S) h)).tensor (basisState (zeroWord (Fin 0)))

def sectorSchedule (sector : K → S) : LegalSchedule (sectorEmissionOrder (K:=K) (S:=S)) :=
  firstSchedule sectorEmissionOrder (copyWord sector)

variable [Nonempty S]

theorem sector_cumulative_return (sector : K → S) (t : ℕ) (ht : 1≤t) :
    (sectorSchedule sector).cumulative t=cliffordCircuitMatrix (copyWord sector) := by
  rw [← LegalSchedule.compiled_matrix]
  unfold sectorSchedule
  rw [first_schedule_compiled_positive sectorEmissionOrder (copyWord sector)
    (by have := Fintype.card_pos (α:=S); omega) t ht]

/-- Actual original legal preparation, with the empty external environment
retained until the physical marginal is taken. No desired quotient is input. -/
theorem sector_physical_return (sector : K → S) (h : K) :
    retainedPhysical sectorEmissionOrder (sectorSchedule sector) (sectorInitial (S:=S) h)
      (Fintype.card S)=basisState (preparedBit sector h) := by
  unfold retainedPhysical sectorInitial
  rw [LegalSchedule.state_physical_marginal,density_tensor_marginal]
  apply density_ext
  change (sectorSchedule sector).cumulative (Fintype.card S)*(basisState (sourceBit (S:=S) h)).matrix*
    ((sectorSchedule sector).cumulative (Fintype.card S))ᴴ=(basisState (preparedBit sector h)).matrix
  rw [sector_cumulative_return sector (Fintype.card S) (Fintype.card_pos (α:=S))]
  exact congrArg Density.matrix (copy_word_source_return sector h)

def sectorCurrentRadiation (sector : K → S) (h : K) : Density (Basis S) :=
  ((sectorSchedule sector).atCut (sectorInitial (S:=S) h) (Fintype.card S)).marginalRight.reindex
    (wireBasisEquiv sectorRadiationWire)

/-- The actual moving-cut radiation, not a projected hidden register. -/
theorem sector_current_radiation_return (sector : K → S) (h : K) :
    sectorCurrentRadiation sector h=basisState (oneHotBasis (sector h)) := by
  unfold sectorCurrentRadiation
  rw [← retained_current_return sectorEmissionOrder (sectorSchedule sector)
    (sectorInitial (S:=S) h) (Fintype.card S),sector_physical_return]
  unfold radiationOfPhysical
  rw [basisState_reindex]
  change ((basisState
    ((fun p : Radiation sectorEmissionOrder (Fintype.card S) => preparedBit sector h p.val),
      (fun p : Hole sectorEmissionOrder (Fintype.card S) => preparedBit sector h p.val))).marginalRight).reindex
      (wireBasisEquiv sectorRadiationWire)=_
  rw [← basisState_tensor,density_tensor_marginal,basisState_reindex]
  congr 1

theorem sector_native_current_iff (sector : K → S) (h j : K) :
    sectorCurrentRadiation sector h=sectorCurrentRadiation sector j ↔ sector h=sector j := by
  rw [sector_current_radiation_return,sector_current_radiation_return]
  exact ⟨fun he => one_hot_basis_injective (basisState_injective he),fun he => by rw [he]⟩

/-- H1 separation is returned from an independently fixed actual terminal
experiment class under the same known schedule, not assumed as a field. -/
theorem sector_native_future_iff (cap : ℕ) (sector : K → S) (h j : K) :
    TerminalLawEq cap (sectorSchedule sector) (sectorInitial (S:=S) h) (sectorInitial (S:=S) j) ↔ h=j := by
  rw [terminal_laws_iff_retained cap (sectorSchedule sector) (Fintype.card S)
    (by omega),sector_physical_return,sector_physical_return]
  constructor
  · intro he
    have hb := basisState_injective he
    by_contra hn
    have hh := congrFun hb (.inl h)
    simp [preparedBit,hn] at hh
  · rintro rfl
    rfl

end SixBirdsBH.Horizon
