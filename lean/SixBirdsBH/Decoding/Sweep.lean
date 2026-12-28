import SixBirdsBH.Decoding.SweepAdapter
import SixBirdsBH.Decoding.AddressWitness

/-! The declared closed P;D language has two actual channel operations.
Every complete operational phase route includes their common charged-H cut.
This is an interval adapter, not a claim that all internal circuit microsteps
are priced by the raw dissimilarity or that every old decoder uses this language.
-/
noncomputable section
namespace SixBirdsBH.Decoding.SweepReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.SurrogatePackaging SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion
open SixBirdsBH.Decoding.Address SixBirdsBH.Decoding.SweepAdapter
open SixBirdsBH.Decoding.AddressWitness SixBirdsBH.Decoding.T8

/-- Exactly the two operations of the closed causal P;D contract. -/
inductive OperationalStep : Phase → Phase → Prop
  | prefix : OperationalStep .input .retained
  | suffix : OperationalStep .retained .answer

def LawfulWalk : Phase → List Phase → Prop
  | _,[] => True
  | a,b::l => OperationalStep a b ∧ LawfulWalk b l

theorem no_bypass : ¬OperationalStep .input .answer := by
  intro h
  cases h

/-- No complete route in this operational language can erase the H endpoint. -/
theorem mandatory_retained_phase (l : List Phase)
    (hl : LawfulWalk .input l) (he : finish Phase.input l=Phase.answer) :
    l=[Phase.retained,Phase.answer] := by
  cases l with
  | nil => simp [finish] at he
  | cons b l =>
    have hb : b=Phase.retained := by cases hl.1; rfl
    subst b
    cases l with
    | nil => simp [finish] at he
    | cons c l =>
      have hc : c=Phase.answer := by cases hl.2.1; rfl
      subst c
      cases l with
      | nil => rfl
      | cons e l => cases hl.2.2.1

theorem canonical_route_is_lawful :
    LawfulWalk Phase.input [Phase.retained,Phase.answer] :=
  ⟨.prefix,.suffix,True.intro⟩

/-- Mapping the actual operation phases gives the very walk used by SPT6. -/
theorem actual_route_image (l : List Phase)
    (hl : LawfulWalk .input l) (he : finish Phase.input l=Phase.answer) :
    l.map phaseIndex=actualPhaseWalk := by
  rw [mandatory_retained_phase l hl he]
  rfl

/-- The resource return is earned on every lawful complete interval route. -/
theorem all_lawful_routes_resource_return {H : Type} [Fintype H] [DecidableEq H]
    (n q : Nat) {PIndex : Type} [Fintype PIndex]
    {K : Fin (n+1) → Type} [∀a,Fintype (K a)]
    (P : KrausFamily (Data n) H PIndex) (D : ∀a,KrausFamily H Bool (K a))
    (hc : Correct n P D) (hbudget : Fintype.card H≤2^q)
    (l : List Phase) (hl : LawfulWalk .input l)
    (he : finish Phase.input l=Phase.answer) :
    cost .bottleneck (threeSlice (n+1 : ℚ) (by positivity)) 0 (l.map phaseIndex)≤q ∧
    (bottleneck (threeSlice (n+1 : ℚ) (by positivity))).dist 0 2≤q := by
  rw [actual_route_image l hl he,actual_walk_bottleneck]
  exact ⟨by exact_mod_cast source_budget_lower_bound n q P D hc hbudget,
    actual_decoder_to_sweep_return n q P D hc hbudget⟩

/-- The bound is attained by the literal source-correct program at the cut;
this makes the source, language and SPT6 return jointly nonvacuous. -/
theorem positive_sharp_sweep (n : Nat) :
    Correct n (SixBirdsBH.Decoding.Memory.basisMemoryProcessor (n+1))
      (fun a => lookupFamily (n+1) a) ∧
    Fintype.card (Data n)=2^(n+1) ∧
    (bottleneck (threeSlice (n+1 : ℚ) (by positivity))).dist 0 2=n+1 ∧
    cost .bottleneck (threeSlice (n+1 : ℚ) (by positivity)) 0 actualPhaseWalk=n+1 :=
  ⟨literal_positive_Correct n,same_carrier_cut_capacity n,
    (three_slice_endpoint (n+1 : ℚ) (by positivity)).1,actual_walk_bottleneck n⟩

/-- Even the single-data-bit source has a retained interface because the
Fin1 suffix is an actual later operation of this language. -/
theorem fin1_later_marker_bound {H : Type} [Fintype H] [DecidableEq H]
    (q : Nat) {PIndex : Type} [Fintype PIndex]
    {K : Fin 1 → Type} [∀a,Fintype (K a)]
    (P : KrausFamily (Data 0) H PIndex) (D : ∀a,KrausFamily H Bool (K a))
    (hc : Correct 0 P D) (hbudget : Fintype.card H≤2^q) : 1≤q :=
  source_budget_lower_bound 0 q P D hc hbudget

#print axioms no_bypass
#print axioms mandatory_retained_phase
#print axioms canonical_route_is_lawful
#print axioms actual_route_image
#print axioms all_lawful_routes_resource_return
#print axioms positive_sharp_sweep
#print axioms fin1_later_marker_bound
end SixBirdsBH.Decoding.SweepReturn
