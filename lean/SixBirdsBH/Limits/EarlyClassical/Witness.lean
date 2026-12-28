import SixBirdsBH.Limits.EarlyClassical.Second
import SixBirdsBH.Limits.EarlyClassical.Source

/-! UNCHECKED until focused receipt: exact ORIGINAL diary coset first/second
moments under actual uniform physical channels. No support probability input. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.EarlyClassical
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.UniformNormalizerChannels
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

def witnessPair (b c : Z→Bool) (hbc:b≠c) : CommutingPair (EarlyWires Z) :=
  ⟨((witnessPauli b).binary,(witnessPauli c).binary),
    witness_binary_nonzero b,witness_binary_nonzero c,
    fun h=>hbc (witness_binary_injective h),witness_commuting b c⟩

def toggledWitness (z : Z) (b : Z→Bool) : Z→Bool := Function.update b z (!b z)

theorem witness_toggle_distinct (z : Z) (b : Z→Bool) : b≠toggledWitness z b := by
  intro h
  have hh := congrFun h z
  cases hb:b z <;> simp [toggledWitness,hb] at hh

def witnessEvent (A : Finset (EarlyWires Z)) (C : PhysicalNormalizerChannel (EarlyWires Z))
    (b : Z→Bool) : Prop := labelImage C (witnessPauli b).binary∈supportedOn A

def witnessCount (A : Finset (EarlyWires Z)) (C : PhysicalNormalizerChannel (EarlyWires Z)) : ℝ :=
  eventCount (witnessEvent A) C

theorem witness_single_probability (z : Z) (A : Finset (EarlyWires Z)) (b : Z→Bool) :
    eventMass uniformChannelLaw (fun C=>witnessEvent A C b)=
      ((4^A.card-1 : ℕ) : ℝ)/((4^Fintype.card (EarlyWires Z)-1 : ℕ) : ℝ) := by
  exact actual_single_support_probability (.inl ()) (.inr (.inr z)) (by simp)
    (witnessPair b (toggledWitness z b) (witness_toggle_distinct z b)) A

theorem witness_pair_probability (z : Z) (A : Finset (EarlyWires Z))
    (b c : Z→Bool) (hbc:b≠c) :
    eventMass uniformChannelLaw (fun C=>witnessEvent A C b ∧ witnessEvent A C c)=
      (((4^A.card-1)*(4^A.card/2-2) : ℕ) : ℝ)/
        (((4^Fintype.card (EarlyWires Z)-1)*(4^Fintype.card (EarlyWires Z)/2-2) : ℕ) : ℝ) := by
  exact actual_pair_support_probability (.inl ()) (.inr (.inr z)) (by simp)
    (witnessPair b c hbc) A

theorem witness_count_mean (z : Z) (A : Finset (EarlyWires Z)) :
    (∑C : PhysicalNormalizerChannel (EarlyWires Z),uniformChannelLaw.mass C*witnessCount A C)=
      (2^Fintype.card Z : ℝ)*
        (((4^A.card-1 : ℕ) : ℝ)/((4^Fintype.card (EarlyWires Z)-1 : ℕ) : ℝ)) := by
  have h := eventCount_mean uniformChannelLaw (witnessEvent A) _ (witness_single_probability z A)
  simpa only [witnessCount,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using h

theorem witness_count_second (z : Z) (A : Finset (EarlyWires Z)) :
    (∑C : PhysicalNormalizerChannel (EarlyWires Z),uniformChannelLaw.mass C*(witnessCount A C)^2)=
      (2^Fintype.card Z : ℝ)*
        (((4^A.card-1 : ℕ) : ℝ)/((4^Fintype.card (EarlyWires Z)-1 : ℕ) : ℝ))+
      (2^Fintype.card Z : ℝ)*((2^Fintype.card Z : ℝ)-1)*
        ((((4^A.card-1)*(4^A.card/2-2) : ℕ) : ℝ)/
          (((4^Fintype.card (EarlyWires Z)-1)*(4^Fintype.card (EarlyWires Z)/2-2) : ℕ) : ℝ)) := by
  have h := eventCount_second uniformChannelLaw (witnessEvent A) _ _
    (witness_single_probability z A) (witness_pair_probability z A)
  simpa only [witnessCount,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using h

theorem positive_witnessCount_exists (A : Finset (EarlyWires Z))
    (C : PhysicalNormalizerChannel (EarlyWires Z)) (h:0<witnessCount A C) :
    ∃b : Z→Bool,witnessEvent A C b := by
  by_contra hn
  have he : ∀b : Z→Bool,¬witnessEvent A C b := by simpa only [not_exists] using hn
  simp [witnessCount,eventCount,he] at h

#print axioms witness_single_probability
#print axioms witness_pair_probability
#print axioms witness_count_mean
#print axioms witness_count_second
#print axioms positive_witnessCount_exists
end SixBirdsBH.Limits.EarlyClassical
