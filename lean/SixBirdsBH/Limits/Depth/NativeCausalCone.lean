import SixBirdsBH.Decoding.CoherentCircuit

/-!
SOURCE CONSTRUCTION ONLY: the primary agent owns compiler checking.

Backward wire-support cones for the actual native parallel gate syntax.
OneGate includes non-Clifford T and T-adjoint; the proof uses no Clifford
normal form. The two-wire bound is derived from PlacedGate.support and the
disjointness field of GateLayer, not assumed as a circuit growth law.

The result covers arbitrary finite widths, including all fresh zero ancilla
wires admitted by CoherentCircuit.Code. It is a syntax/cardinality theorem.
No density-factorization, source exclusion, recovery lower bound, or
design-implies-hardness assertion is supplied here.
-/

noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Limits.Depth.NativeCausalCone
attribute [local instance] Classical.propDecidable

open SixBirdsBH.Decoding SixBirdsBH.Recovery
open SixBirdsBH.Decoding.CoherentCircuit

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem mem_gateSupport_iff_touches (g : PlacedGate W) (q : W) :
    q∈g.support ↔ g.touches q := by
  cases g with
  | single g p => simp [PlacedGate.support,PlacedGate.touches]
  | cx p => simp [PlacedGate.support,PlacedGate.touches]

theorem gate_support_card_le_two (g : PlacedGate W) : g.support.card≤2 := by
  cases g with
  | single g q => simp [PlacedGate.support]
  | cx p => simp [PlacedGate.support,p.property]

/-- Native parallel-layer disjointness permits only one gate at a wire. -/
theorem unique_gate_at_wire (L : GateLayer W) (g k : PlacedGate W)
    (hg : g∈L.val) (hk : k∈L.val) (q : W)
    (hqg : q∈g.support) (hqk : q∈k.support) : g=k := by
  by_contra hne
  have hd := L.property.2 hg hk hne
  exact Set.disjoint_left.mp hd
    ((mem_gateSupport_iff_touches g q).mp hqg)
    ((mem_gateSupport_iff_touches k q).mp hqk)

/-- Backward support of one output wire through one literal native layer.
An untouched wire retains itself; a touched wire brings its full gate block. -/
def wireCone (L : GateLayer W) (q : W) : Finset W :=
  Finset.univ.filter (fun p => p=q ∨
    ∃ g∈L.val, q∈g.support ∧ p∈g.support)

theorem mem_wireCone (L : GateLayer W) (p q : W) :
    p∈wireCone L q ↔ p=q ∨ ∃ g∈L.val, q∈g.support ∧ p∈g.support := by
  simp [wireCone]

theorem wireCone_eq_support (L : GateLayer W) (g : PlacedGate W)
    (hg : g∈L.val) (q : W) (hq : q∈g.support) : wireCone L q=g.support := by
  apply Finset.Subset.antisymm
  · intro p hp
    rcases (mem_wireCone L p q).mp hp with he | ⟨k,hk,hqk,hpk⟩
    · subst p
      exact hq
    · have he := unique_gate_at_wire L k g hk hg q hqk hq
      simpa only [he] using hpk
  · intro p hp
    exact (mem_wireCone L p q).mpr (Or.inr ⟨g,hg,hq,hp⟩)

theorem wireCone_eq_singleton (L : GateLayer W) (q : W)
    (hidle : ∀ g∈L.val, q∉g.support) : wireCone L q={q} := by
  ext p
  rw [mem_wireCone,Finset.mem_singleton]
  constructor
  · rintro (he | ⟨g,hg,hq,hp⟩)
    · exact he
    · exact (hidle g hg hq).elim
  · exact Or.inl

theorem wireCone_card_le_two (L : GateLayer W) (q : W) : (wireCone L q).card≤2 := by
  by_cases ht : ∃ g∈L.val, q∈g.support
  · rcases ht with ⟨g,hg,hq⟩
    rw [wireCone_eq_support L g hg q hq]
    exact gate_support_card_le_two g
  · rw [wireCone_eq_singleton L q (fun g hg hq => ht ⟨g,hg,hq⟩)]
    simp

/-- The exact support-closure of a selected output set through one layer. -/
def layerCone (L : GateLayer W) (S : Finset W) : Finset W :=
  S.biUnion (wireCone L)

theorem mem_layerCone (L : GateLayer W) (S : Finset W) (p : W) :
    p∈layerCone L S ↔ p∈S ∨
      ∃ g∈L.val, p∈g.support ∧ ∃ q∈S, q∈g.support := by
  constructor
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨q,hq,hpq⟩
    rcases (mem_wireCone L p q).mp hpq with he | ⟨g,hg,hqg,hpg⟩
    · exact Or.inl (he.symm ▸ hq)
    · exact Or.inr ⟨g,hg,hpg,q,hq,hqg⟩
  · rintro (hp | ⟨g,hg,hpg,q,hq,hqg⟩)
    · exact Finset.mem_biUnion.mpr ⟨p,hp,(mem_wireCone L p p).mpr (Or.inl rfl)⟩
    · exact Finset.mem_biUnion.mpr ⟨q,hq,(mem_wireCone L p q).mpr (Or.inr ⟨g,hg,hqg,hpg⟩)⟩

theorem subset_layerCone (L : GateLayer W) (S : Finset W) : S⊆layerCone L S := by
  intro p hp
  exact (mem_layerCone L S p).mpr (Or.inl hp)

theorem layerCone_mono (L : GateLayer W) {S T : Finset W} (hst : S⊆T) :
    layerCone L S⊆layerCone L T := by
  intro p hp
  rcases Finset.mem_biUnion.mp hp with ⟨q,hq,hpq⟩
  exact Finset.mem_biUnion.mpr ⟨q,hst hq,hpq⟩

/-- Every native gate that intersects the selected set is included in full. -/
theorem support_subset_layerCone (L : GateLayer W) (S : Finset W)
    (g : PlacedGate W) (hg : g∈L.val) (q : W) (hq : q∈S) (hqg : q∈g.support) :
    g.support⊆layerCone L S := by
  intro p hp
  exact (mem_layerCone L S p).mpr (Or.inr ⟨g,hg,hp,q,hq,hqg⟩)

theorem layerCone_card_le (L : GateLayer W) (S : Finset W) :
    (layerCone L S).card≤2*S.card := by
  calc
    _ ≤ ∑ q∈S, (wireCone L q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q∈S, 2 := Finset.sum_le_sum (fun q _ => wireCone_card_le_two L q)
    _ = _ := by simp [Nat.mul_comm]

/-- Actual instruction chronology is first head, then tail; backward support
therefore traverses the tail first, matching layerWordMatrix's product order. -/
def backwardCone : List (GateLayer W) → Finset W → Finset W
  | [],S => S
  | L::w,S => layerCone L (backwardCone w S)

theorem backwardCone_nil (S : Finset W) : backwardCone [] S=S := rfl

theorem backwardCone_cons (L : GateLayer W) (w : List (GateLayer W)) (S : Finset W) :
    backwardCone (L::w) S=layerCone L (backwardCone w S) := rfl

theorem backwardCone_append (u v : List (GateLayer W)) (S : Finset W) :
    backwardCone (u++v) S=backwardCone u (backwardCone v S) := by
  induction u with
  | nil => rfl
  | cons L u ih => simpa only [List.cons_append,backwardCone] using congrArg (layerCone L) ih

theorem subset_backwardCone (w : List (GateLayer W)) (S : Finset W) :
    S⊆backwardCone w S := by
  induction w with
  | nil => exact Finset.Subset.refl _
  | cons L w ih => exact ih.trans (subset_layerCone L (backwardCone w S))

theorem backwardCone_mono (w : List (GateLayer W)) {S T : Finset W} (hst : S⊆T) :
    backwardCone w S⊆backwardCone w T := by
  induction w with
  | nil => exact hst
  | cons L w ih => exact layerCone_mono L ih

/-- The light-cone cardinal bill is earned from each actual disjoint layer. -/
theorem backwardCone_card_le (w : List (GateLayer W)) (S : Finset W) :
    (backwardCone w S).card≤2^w.length*S.card := by
  induction w with
  | nil => simp [backwardCone]
  | cons L w ih =>
    calc
      _ ≤ 2*(backwardCone w S).card := layerCone_card_le L _
      _ ≤ 2*(2^w.length*S.card) := Nat.mul_le_mul_left 2 ih
      _ = _ := by simp only [List.length_cons,pow_succ]; ring

section ActualCoherentCodes

variable {D : Type*} [Fintype D] [DecidableEq D] {cap depth : ℕ}

/-- Extract a literal layer witness from syntactic GateOnly membership.
The native instruction word, ancilla width, outputs and chart are retained. -/
def codeLayers (c : Code W D cap depth) : List (GateLayer (AncillaWires W c.val.1.1.val)) :=
  Classical.choose ((gate_only_iff_layers c.val).mp c.property)

theorem codeLayers_spec (c : Code W D cap depth) :
    (codeLayers c).length≤depth ∧ c.val.1.2.1.val=layerInstructions (codeLayers c) :=
  Classical.choose_spec ((gate_only_iff_layers c.val).mp c.property)

theorem codeLayers_gate_bill (c : Code W D cap depth) :
    multiGateDepth c.val.1.2.1.val=(codeLayers c).length := by
  rw [(codeLayers_spec c).2]
  exact (layer_bill (codeLayers c)).1

/-- Backward cone on the actual original-plus-fresh-ancilla wire carrier. -/
def codeCone (c : Code W D cap depth) : Finset (AncillaWires W c.val.1.1.val) :=
  backwardCone (codeLayers c) c.val.1.2.2.1

theorem code_output_card (c : Code W D cap depth) : c.val.1.2.2.1.card=Fintype.card D := by
  exact (Fintype.card_coe _).symm.trans (Fintype.card_congr c.val.2)

theorem codeCone_card_gate_depth (c : Code W D cap depth) :
    (codeCone c).card≤2^(multiGateDepth c.val.1.2.1.val)*Fintype.card D := by
  have hc := backwardCone_card_le (codeLayers c) c.val.1.2.2.1
  rw [code_output_card c,← codeLayers_gate_bill c] at hc
  exact hc

theorem codeCone_card_le (c : Code W D cap depth) :
    (codeCone c).card≤2^depth*Fintype.card D := by
  have hc := backwardCone_card_le (codeLayers c) c.val.1.2.2.1
  rw [code_output_card c] at hc
  exact hc.trans (Nat.mul_le_mul_right _
    (pow_le_pow_right₀ (by norm_num : 1≤(2 : ℕ)) (codeLayers_spec c).1))

theorem codeCone_single_output (c : Code W D cap depth) (hD : Fintype.card D=1) :
    (codeCone c).card≤2^depth := by
  simpa only [hD,Nat.mul_one] using codeCone_card_le c

end ActualCoherentCodes

#print axioms mem_gateSupport_iff_touches
#print axioms gate_support_card_le_two
#print axioms unique_gate_at_wire
#print axioms wireCone
#print axioms mem_wireCone
#print axioms wireCone_eq_support
#print axioms wireCone_eq_singleton
#print axioms wireCone_card_le_two
#print axioms layerCone
#print axioms mem_layerCone
#print axioms subset_layerCone
#print axioms layerCone_mono
#print axioms support_subset_layerCone
#print axioms layerCone_card_le
#print axioms backwardCone
#print axioms backwardCone_nil
#print axioms backwardCone_cons
#print axioms backwardCone_append
#print axioms subset_backwardCone
#print axioms backwardCone_mono
#print axioms backwardCone_card_le
#print axioms codeLayers
#print axioms codeLayers_spec
#print axioms codeLayers_gate_bill
#print axioms codeCone
#print axioms code_output_card
#print axioms codeCone_card_gate_depth
#print axioms codeCone_card_le
#print axioms codeCone_single_output

end SixBirdsBH.Limits.Depth.NativeCausalCone
