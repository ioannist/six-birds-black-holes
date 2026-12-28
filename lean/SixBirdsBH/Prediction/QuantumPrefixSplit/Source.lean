import SixBirdsBH.Evaporation.OriginalCircuitReturn.Entropy
import SixBirdsBH.Evaporation.UniformNormalizerChannels.Law

/-! P137 UNCOMPILED source primitives. These are the ORIGINAL valid source
and actual legal schedules, rather than a record carrying a marginal/entropy
criterion. The remaining full source diagrams are itemized in the P137 plan.
No compiler has been invoked for this source. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Prediction.QuantumPrefixSplit
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation.OriginalCircuitReturn
open SixBirdsBH.Evaporation.UniformNormalizerChannels

def bellPairPrefix : List (CliffordGate (Fin 3)) :=
  [.cx 0 2 (by decide),.cx 2 0 (by decide),.cx 0 2 (by decide),
    .single .h 0,.cx 0 1 (by decide)]

def ghzPrefix : List (CliffordGate (Fin 3)) := [.cx 0 1 (by decide)]

def prefixOrder : Fin 3 ≃ Fin 3 := Equiv.refl _

def stageZero (t : Fin 3) (h : t.val=0) : Fin 3 ↪ Hole prefixOrder t.val where
  toFun q := ⟨q,by simp [prefixOrder,h]⟩
  inj' _ _ he := congrArg Subtype.val he

def stageOne (t : Fin 3) (h : t.val=1) : Fin 2 ↪ Hole prefixOrder t.val where
  toFun q := ⟨⟨q.val+1,by omega⟩,by simp [prefixOrder,h]⟩
  inj' x y he := by
    apply Fin.ext
    have hv := congrArg (fun q => q.val.val) he
    dsimp at hv
    omega

/-- The first word is on all active physical wires. The future word is only
on original physical1,2; emitted0 and inaccessible Ref are never addressed. -/
def prefixSchedule (preWord : List (CliffordGate (Fin 3)))
    (future : List (CliffordGate (Fin 2))) : LegalSchedule prefixOrder where
  word t := if h0 : t.val=0 then preWord.map (CliffordGate.map (stageZero t h0))
    else if h1 : t.val=1 then future.map (CliffordGate.map (stageOne t h1)) else []

def prefixInput : Density (Basis (Fin 3) × Basis (Fin 1)) :=
  quantumInput 3 1 0 (by decide) 0

theorem prefixInput_production_valid : ProductionValid 3 1 0 0 0 true false := by norm_num [ProductionValid]

/-- Exact original input source chain, with one diary Ref and no E_F wires. -/
theorem prefixInput_original : prefixInput =
    productSource (n:=3) (e:=1) (N:=4) rfl (originalQuantum 3 1 0 (by decide) 0) := rfl

/-- Every actual future generator lies on the still-active physical hole.
The source may be arbitrarily correlated with Ref; legality is operator-level. -/
theorem future_step_support (preWord : List (CliffordGate (Fin 3)))
    (future : List (CliffordGate (Fin 2)))
    (g : CliffordGate (Fin 3))
    (hg : g ∈ (prefixSchedule preWord future).compiledStep (1 : Fin 3)) :
    ∀ q ∈ g.support, 1 ≤ q.val := by
  simpa [prefixOrder] using
    (prefixSchedule preWord future).compiledStep_legal (1 : Fin 3) g hg

/-- No tiny census or uniform-word multiplicity premise: identity is an
actual positive atom of the complete finite law on physical hole channels. -/
theorem identity_future_positive :
    0 < (uniformChannelLaw (W:=Fin 2)).mass
      (normalizerChannel 1 identity_isWireClifford) := uniformChannel_positive _

#print axioms prefixInput_production_valid
#print axioms prefixInput_original
#print axioms future_step_support
#print axioms identity_future_positive
end SixBirdsBH.Prediction.QuantumPrefixSplit
