import SixBirdsBH.Limits.OptimizedBudget.AntiPair

/-! Shared finite carrier only: independent actual Pauli rows with declared
Gram matrix. No completion, orbit, uniformity, cardinality or success field. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical
variable {W : Type*} [Fintype W] [DecidableEq W]

def GramTuple (W : Type*) [Fintype W] (ell : ℕ) (G : Fin ell→Fin ell→ZMod 2) :=
  {rows : Fin ell→BinaryLabel W // LinearIndependent (ZMod 2) rows ∧
    ∀i j,labelPairing (rows i) (rows j)=G i j}

instance (ell : ℕ) (G : Fin ell→Fin ell→ZMod 2) : Fintype (GramTuple W ell G) := by
  unfold GramTuple
  infer_instance
instance (ell : ℕ) (G : Fin ell→Fin ell→ZMod 2) : DecidableEq (GramTuple W ell G) := Classical.decEq _

def gramTupleAction {ell : ℕ} {G : Fin ell→Fin ell→ZMod 2}
    (C : PhysicalNormalizerChannel W) (p : GramTuple W ell G) : GramTuple W ell G :=
  ⟨fun i=>labelImage C (p.val i),by
    constructor
    · have hli := p.property.1
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro a ha i
      have he : labelImage C (∑j,a j • p.val j)=labelImage C 0 := by
        simpa only [map_sum,map_smul,map_zero] using ha
      exact hli a ((labelImage C).injective he) i
    · intro i j
      exact (wordBinary_pairing (channelWord C) _ _).trans (p.property.2 i j)⟩

theorem gramTupleAction_mul {ell : ℕ} {G : Fin ell→Fin ell→ZMod 2}
    (A B : PhysicalNormalizerChannel W) (p : GramTuple W ell G) :
    gramTupleAction (channelMul A B) p=gramTupleAction A (gramTupleAction B p) := by
  apply Subtype.ext
  funext i
  exact labelImage_mul A B (p.val i)

theorem gramTupleAction_injective {ell : ℕ} {G : Fin ell→Fin ell→ZMod 2}
    (A : PhysicalNormalizerChannel W) : Function.Injective (gramTupleAction (G:=G) A) := by
  intro p q h
  apply Subtype.ext
  funext i
  exact (labelImage A).injective (congrArg (fun r : GramTuple W ell G=>r.val i) h)

def gramTupleLaw {ell : ℕ} {G : Fin ell→Fin ell→ZMod 2}
    (p : GramTuple W ell G) : FiniteLaw (GramTuple W ell G) :=
  uniformChannelLaw.push (fun C=>gramTupleAction C p)

end SixBirdsBH.Limits.OptimizedBudget
