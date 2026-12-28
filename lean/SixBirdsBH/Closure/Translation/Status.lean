import SixBirdsBH.Closure.Translation.Recovery
import SixBirdsBH.Decoding.Status.Core
import SixBirdsBH.Limits.Depth.NativeDepthMinimum
import SixBirdsBH.Decoding.PartialCutCoherentCompiler

/-! Exact coherent implementation status at ONE fixed ancillary cap.
The language is the accepted native gate-only CoherentCircuit.Code, with
fresh-zero preparation and its actual selected output wires. Its optional
minimum is none precisely when no exact code exists at ANY finite depth.
It is not zero, an unknown-at-grade marker, or an executable unbounded search.

Successful codes supply genuine channels through quantumCodeFamily. The
original source below retains Ref/E_F; before coherent collapse no exact
channel exists. After collapse the actual compiler supplies finite existence
when its paid card D ancillas fit the cap. No completeness at smaller caps or
general native intermediate cuts is inferred. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.Translation.Status

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Prediction
open SixBirdsBH.Decoding.CoherentCircuit
open SixBirdsBH.Limits.Depth.NativeDepthMinimum
open SixBirdsBH.Decoding.PartialCutCoherentCompiler
attribute [local instance] Classical.propDecidable

universe u v
variable {W : Type u} {D : Type v} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

/-- One fixed-cap language across ALL finite depth bounds. The success
predicate and current budget do not participate in its syntax admission. -/
abbrev Language (cap : ℕ) := Σ depth : ℕ,Code W D cap depth

def Correct {cap : ℕ} (rho : Density (Basis D × Basis W))
    (c : Language (W:=W) (D:=D) cap) : Prop := ExactSuccess c.2 rho

/-- The charged resource is the code's ACTUAL gate-layer bill, rather than
the arbitrary upper-bound index at which that same code was presented. -/
def Fits {cap : ℕ} (budget : ℕ) (c : Language (W:=W) (D:=D) cap) : Prop :=
  multiGateDepth c.2.val.1.2.1.val≤budget

def status (cap budget : ℕ) (rho : Density (Basis D × Basis W))
    (s : SixBirdsBH.Decoding.Status.Core.MathematicalStatus) : Prop :=
  SixBirdsBH.Decoding.Status.Core.Holds (CoherentRecovery rho)
    (Correct (cap:=cap) rho) (Fits budget) s

/-- none means no exact same-language code at any finite depth. When there
is a code, reuse the accepted attained minimum; some 0 is a legitimate
zero-depth success and is distinct from none. -/
def optionalDepth (cap : ℕ) (rho : Density (Basis D × Basis W)) : Option ℕ :=
  if hex : HasFiniteDecoder cap rho then some (minimumDepth cap rho hex) else none

/-- An exact code gives a genuine physical quantum channel on THIS source,
retaining the complete reference. Code syntax is not substituted for a
semantic channel or for computational-basis-only diary recovery. -/
theorem code_channel_sound {cap depth : ℕ} (c : Code W D cap depth)
    (rho : Density (Basis D × Basis W)) (hc : ExactSuccess c rho) : CoherentRecovery rho := by
  letI : Fintype (MultiHistory c.val.1.2.1.val) := programHistoryFintype _
  apply coherent_of_family rho (quantumCodeFamily c.val)
  exact (quantumCodeFamily_run c.val rho).trans hc

private theorem has_code_iff (cap : ℕ) (rho : Density (Basis D × Basis W)) :
    SixBirdsBH.Decoding.Status.Core.HasCode (Correct (cap:=cap) rho) ↔
      HasFiniteDecoder cap rho := by
  constructor
  · rintro ⟨⟨depth,c⟩,hc⟩
    exact ⟨depth,c,hc⟩
  · rintro ⟨depth,c,hc⟩
    exact ⟨⟨depth,c⟩,hc⟩

theorem optionalDepth_none_iff (cap : ℕ) (rho : Density (Basis D × Basis W)) :
    optionalDepth cap rho=none ↔ ¬HasFiniteDecoder cap rho := by
  unfold optionalDepth
  split_ifs <;> simp_all

/-- Every some d is an attained minimum ACTUAL bill, with an exact code
witness and exclusion of all smaller depths in the SAME fixed-cap language. -/
theorem optionalDepth_some_witness (cap : ℕ) (rho : Density (Basis D × Basis W))
    (d : ℕ) (hd : optionalDepth cap rho=some d) :
    ∃ c : Code W D cap d,ExactSuccess c rho ∧
      multiGateDepth c.val.1.2.1.val=d ∧
      ∀ b,b<d → ¬∃ code : Code W D cap b,ExactSuccess code rho := by
  by_cases hex : HasFiniteDecoder cap rho
  · have he : minimumDepth cap rho hex=d := by
      apply Option.some.inj
      simpa only [optionalDepth,dif_pos hex] using hd
    subst d
    obtain ⟨c,hc,hbill⟩ := minimumDepth_actual_bill cap rho hex
    exact ⟨c,hc,hbill,fun b hb => (no_code_iff_over_budget cap b rho hex).mpr hb⟩
  · have hn := (optionalDepth_none_iff cap rho).mpr hex
    rw [hn] at hd
    cases hd

/-- Regrading earns equivalence between an actual fitting bill and the
accepted bounded-code type. It keeps ancillas, word, outputs and wire chart. -/
theorem at_budget_iff (cap budget : ℕ) (rho : Density (Basis D × Basis W)) :
    SixBirdsBH.Decoding.Status.Core.AtBudget (Correct (cap:=cap) rho) (Fits budget) ↔
      ∃ c : Code W D cap budget,ExactSuccess c rho := by
  constructor
  · rintro ⟨⟨depth,c⟩,hc,hfit⟩
    have hb := code_bill c
    have hd : multiDepth c.val.1.2.1.val≤budget := by
      change multiGateDepth c.val.1.2.1.val≤budget at hfit
      simpa only [hb.2.2.1] using hfit
    exact ⟨regrade c hb.1 hd,(regrade_exact c hb.1 hd rho).mpr hc⟩
  · rintro ⟨c,hc⟩
    have hb := code_bill c
    exact ⟨⟨budget,c⟩,hc,hb.2.2.1.trans_le hb.2.2.2⟩

/-- Exact status translation. Over-budget includes genuine finite existence;
no-code retains semantic existence and language nonexistence separately. -/
theorem status_cases (cap budget : ℕ) (rho : Density (Basis D × Basis W)) :
    (status cap budget rho .noSemantic ↔ ¬CoherentRecovery rho) ∧
    (status cap budget rho .noCode ↔ CoherentRecovery rho ∧ optionalDepth cap rho=none) ∧
    (status cap budget rho .overBudget ↔
      ∃ d,optionalDepth cap rho=some d ∧ budget<d) ∧
    (status cap budget rho .accessible ↔
      ∃ d,optionalDepth cap rho=some d ∧ d≤budget) := by
  refine ⟨Iff.rfl,?_,?_,?_⟩
  · change (CoherentRecovery rho ∧
      ¬SixBirdsBH.Decoding.Status.Core.HasCode (Correct (cap:=cap) rho)) ↔ _
    rw [has_code_iff,optionalDepth_none_iff]
  · by_cases hex : HasFiniteDecoder cap rho
    · simp [status,SixBirdsBH.Decoding.Status.Core.Holds,has_code_iff,at_budget_iff,
        optionalDepth,hex,no_code_iff_over_budget cap budget rho hex]
    · simp [status,SixBirdsBH.Decoding.Status.Core.Holds,has_code_iff,optionalDepth,hex]
  · by_cases hex : HasFiniteDecoder cap rho
    · simp [status,SixBirdsBH.Decoding.Status.Core.Holds,at_budget_iff,
        optionalDepth,hex,code_at_budget_iff cap budget rho hex]
    · have hn : ¬∃ c : Code W D cap budget,ExactSuccess c rho := by
        rintro ⟨c,hc⟩
        exact hex ⟨budget,c,hc⟩
      simp [status,SixBirdsBH.Decoding.Status.Core.Holds,at_budget_iff,optionalDepth,hex,hn]

/-- Sound actual channel semantics supplies the hypothesis of the accepted
four-way partition. This is classical existence, not an unbounded algorithm. -/
theorem status_partition (cap budget : ℕ) (rho : Density (Basis D × Basis W)) :
    ∃! s,status cap budget rho s :=
  SixBirdsBH.Decoding.Status.Core.mathematical_partition _ _ _
    (fun c hc => code_channel_sound c.2 rho hc)

section OriginalSource

variable {F Z : Type v} [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- The actual original Ref/access state after evolving the full coherent
Ref/E_F purification. Only the actual inaccessible complement is traced. -/
def source (S : LegalSchedule order) (c : EvaporationClock n) :=
  referenceAccess (coherentScheduleState S c ∅)

/-- Actual named-wire identification of empty-interior access with radiation;
it is not an arbitrary basis permutation or a supplied source equality. -/
def radiationWire (c : EvaporationClock n) :
    Selected (accessSet (order:=order) c ∅) ≃ Radiation order c.val :=
  Equiv.subtypeEquivRight (fun p => by simp [accessSet,radiationSet])

/-- Earned source chart to literal radiation. The right side is the original
physical evolution of the formation mean, with Ref retained and Hole traced;
the mean itself is the accepted trace of the actual E_F purification. -/
theorem source_radiation_return (S : LegalSchedule order) (c : EvaporationClock n) :
    (source S c).reindex
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (radiationWire (order:=order) c))) =
      (((S.state (coherentAveragedInitial (D:=D) (F:=F) (Z:=Z)) c.val).reindex
        (LegalSchedule.chart order c.val)).reindex
          (jointRadiationChart _ _ (Basis D))).marginalRight := by
  unfold source
  rw [coherentScheduleState,coherent_trace_referenceAccess,coherent_state_trace_environment]
  let f : Unselected (accessSet (order:=order) c ∅) ≃ Hole order c.val :=
    Equiv.subtypeEquivRight (fun p => by simp [accessSet,radiationSet])
  have diagram : (referenceAccessChart (accessSet (order:=order) c ∅)).trans
      (Equiv.prodCongr
        (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (radiationWire (order:=order) c)))
        (wireBasisEquiv f)) =
      (LegalSchedule.chart order c.val).trans (jointRadiationChart _ _ (Basis D)) := by
    apply Equiv.ext
    intro p
    rfl
  rw [← density_marginal_reindex_prod _ _ (wireBasisEquiv f),
    density_reindex_trans,diagram,density_reindex_trans]

private theorem original_gate_only (S : LegalSchedule order) (c : EvaporationClock n)
    (hs : CoherentSuccess S c ∅) : GateOnly (originalCode S c ∅ hs) := by
  let word := NativeOutput.nativePlacedWord (originalWord S c ∅ hs)
  change ∃ layers : List (GateLayer (AncillaWires (Selected (accessSet (order:=order) c ∅))
      (Fintype.card D))),gateInstructions word=layerInstructions layers
  refine ⟨word.map singletonLayer,?_⟩
  simp only [gateInstructions,layerInstructions,List.map_map,Function.comp_def]

/-- Constructed post-boundary finite decoder when its ACTUAL paid cap fits.
The same native compiler code has card D fresh outputs, no measurements and
zero T count. Its declared upper bound is earned from its literal word.
This supplies no completeness theorem at a smaller cap. -/
theorem original_compiler_finite (S : LegalSchedule order) (c : EvaporationClock n)
    (cap : ℕ) (hcap : Fintype.card D≤cap) (hc : coherentCollapseTime S≤c.val) :
    HasFiniteDecoder cap (source S c) ∧
    ∃ code : Code (Selected (accessSet (order:=order) c ∅)) D cap
        (compilationBound (order:=order) c ∅),
      ExactSuccess code (source S c) ∧ code.val.1.1.val=Fintype.card D ∧
      multiGateCount code.val.1.2.1.val≤compilationBound (order:=order) c ∅ ∧
      multiGateDepth code.val.1.2.1.val≤compilationBound (order:=order) c ∅ ∧
      multiMeasurementRounds code.val.1.2.1.val=0 ∧ multiTCount code.val.1.2.1.val=0 := by
  let hs : CoherentSuccess S c ∅ := (coherentBudget_zero_iff S c).mp
    ((coherentBudget_zero_iff_after_collapse S c).mpr hc)
  let base : Code (Selected (accessSet (order:=order) c ∅)) D (Fintype.card D)
      (originalWord S c ∅ hs).length := ⟨originalCode S c ∅ hs,original_gate_only S c hs⟩
  have hb := original_code_bill S c ∅ hs
  have ha : base.val.1.1.val≤cap := by
    change (originalCode S c ∅ hs).1.1.val≤cap
    rw [hb.1]
    exact hcap
  have hd : multiDepth base.val.1.2.1.val≤compilationBound (order:=order) c ∅ :=
    (code_bill base).2.2.2.trans (original_word_bound S c ∅ hs)
  let code := regrade base ha hd
  have he : ExactSuccess code (source S c) :=
    (regrade_exact base ha hd (source S c)).mpr (original_code_exact S c ∅ hs)
  exact ⟨⟨_,code,he⟩,code,he,hb⟩

/-- Before the exact semantic boundary no quantum channel and therefore no
same-language exact code exists, for ANY fixed ancillary cap and ANY depth.
The optional minimum is none; this is not an over-budget or unknown claim. -/
theorem before_collapse_exclusion (S : LegalSchedule order) (c : EvaporationClock n)
    (cap : ℕ) (hc : c.val<coherentCollapseTime S) :
    ¬CoherentRecovery (source S c) ∧ optionalDepth cap (source S c)=none ∧
      ∀ depth,∀ code : Code (Selected (accessSet (order:=order) c ∅)) D cap depth,
        ¬ExactSuccess code (source S c) := by
  have hs : ¬CoherentRecovery (source S c) :=
    (SixBirdsBH.Closure.Translation.Recovery.coherent_radiation_channel_boundary S c).2.mpr hc
  have hn : ¬HasFiniteDecoder cap (source S c) := by
    rintro ⟨depth,code,hcode⟩
    exact hs (code_channel_sound code (source S c) hcode)
  exact ⟨hs,(optionalDepth_none_iff cap (source S c)).mpr hn,
    fun depth code hcode => hn ⟨depth,code,hcode⟩⟩

/-- Exact language/semantic boundary ONLY on the proved sufficient-cap
scope. At smaller caps a semantic decoder and a language no-code status must
remain distinct until an actual completeness proof is supplied. -/
theorem sufficient_cap_boundary (S : LegalSchedule order) (c : EvaporationClock n)
    (cap : ℕ) (hcap : Fintype.card D≤cap) :
    (HasFiniteDecoder cap (source S c) ↔ coherentCollapseTime S≤c.val) ∧
    (optionalDepth cap (source S c)=none ↔ c.val<coherentCollapseTime S) := by
  have h : HasFiniteDecoder cap (source S c) ↔ coherentCollapseTime S≤c.val := by
    constructor
    · rintro ⟨depth,code,hcode⟩
      exact (SixBirdsBH.Closure.Translation.Recovery.coherent_radiation_channel_boundary S c).1.mp
        (code_channel_sound code (source S c) hcode)
    · intro hc
      exact (original_compiler_finite S c cap hcap hc).1
  exact ⟨h,(optionalDepth_none_iff cap (source S c)).trans
    (by simpa only [not_le] using not_congr h)⟩

/-- After collapse, at sufficient actual cap, the optional minimum is some
attained depth bounded by the actual compiler bill. Together with status_cases
and optionalDepth_some_witness this yields witness plus strict exclusion for
every over-budget claim; it is no channel-optimal fidelity or hardness bound. -/
theorem after_collapse_minimum (S : LegalSchedule order) (c : EvaporationClock n)
    (cap : ℕ) (hcap : Fintype.card D≤cap) (hc : coherentCollapseTime S≤c.val) :
    ∃ d,optionalDepth cap (source S c)=some d ∧
      d≤compilationBound (order:=order) c ∅ := by
  obtain ⟨hex,code,hcode,_⟩ := original_compiler_finite S c cap hcap hc
  exact ⟨minimumDepth cap (source S c) hex,by simp only [optionalDepth,dif_pos hex],
    minimumDepth_le_of_success cap (source S c) hex code hcode⟩

end OriginalSource

#print axioms Language
#print axioms Correct
#print axioms Fits
#print axioms status
#print axioms optionalDepth
#print axioms code_channel_sound
#print axioms optionalDepth_none_iff
#print axioms optionalDepth_some_witness
#print axioms at_budget_iff
#print axioms status_cases
#print axioms status_partition
#print axioms source
#print axioms radiationWire
#print axioms source_radiation_return
#print axioms original_compiler_finite
#print axioms before_collapse_exclusion
#print axioms sufficient_cap_boundary
#print axioms after_collapse_minimum

end SixBirdsBH.Closure.Translation.Status
