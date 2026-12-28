import SixBirdsBH.Limits.OptimizedBudget.GramTupleRefinedCard
import SixBirdsBH.Limits.OptimizedBudget.GramTupleCompletion

/-! Exact hyperbolic-frame counts for the critical island calculation. The
ordered basis exposes one symplectic pair at a time, so the solutions of
the next-row pairing constraints can be counted before testing independence. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Limits.IslandCriticalFrameCount
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.NormalizerFrames
open SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable

variable {W : Type*} [Fintype W] [DecidableEq W]

private def pairedGram (d : ℕ) (i j : Fin d) : ZMod 2 :=
  if i.val / 2 = j.val / 2 ∧ i.val % 2 ≠ j.val % 2 then 1 else 0

private theorem pairedGram_alternating (d : ℕ) : AlternatingGram (pairedGram d) := by
  refine ⟨fun i => by simp [pairedGram], fun i j => ?_⟩
  unfold pairedGram
  apply if_congr (show (i.val / 2 = j.val / 2 ∧ i.val % 2 ≠ j.val % 2) ↔
    (j.val / 2 = i.val / 2 ∧ j.val % 2 ≠ i.val % 2) from
      ⟨fun x => ⟨x.1.symm, Ne.symm x.2⟩, fun x => ⟨x.1.symm, Ne.symm x.2⟩⟩) rfl rfl

private def partner {j : ℕ} (i : Fin (2*j)) : Fin (2*j) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
    have := i.isLt
    split_ifs <;> omega⟩

private theorem partner_gram {j : ℕ} (i k : Fin (2*j)) :
    pairedGram (2*j) (partner i) k = if k = i then 1 else 0 := by
  simp only [pairedGram, Fin.ext_iff]
  have hr : ((partner i).val / 2 = k.val / 2 ∧ (partner i).val % 2 ≠ k.val % 2) ↔
      k.val = i.val := by
    dsimp [partner]
    split_ifs <;> omega
  exact if_congr hr rfl rfl

omit [DecidableEq W] in
/-- After complete pairs, the only old-span vector in the zero-pairing
fiber is zero. The coefficient on each axis is read by its partner. -/
private theorem even_span_zero {j : ℕ} (p : GramTuple W (2*j) (pairedGram (2*j)))
    {x : BinaryLabel W} (hx : x ∈ Submodule.span (ZMod 2) (Set.range p.val))
    (hz : pairingMap p.val x = 0) : x = 0 := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hx
  have hc (i : Fin (2*j)) : a i = 0 := by
    have hi := congrFun hz (partner i)
    change labelPairing (p.val (partner i)) x = 0 at hi
    rw [← ha, map_sum] at hi
    simpa only [map_smul, smul_eq_mul, p.property.2, partner_gram,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hi
  rw [← ha]
  simp [hc]

private def evenFiberSplit {j : ℕ} (p : GramTuple W (2*j) (pairedGram (2*j))) :
    {x : BinaryLabel W // pairingMap p.val x = 0} ≃ NextGramRow p.val 0 ⊕ Unit where
  toFun x := if hx : x.val ∈ Submodule.span (ZMod 2) (Set.range p.val)
    then .inr () else .inl ⟨x.val, x.property, hx⟩
  invFun := Sum.elim (fun x => ⟨x.val, x.property.1⟩) (fun _ => ⟨0, map_zero _⟩)
  left_inv x := by
    dsimp only
    split_ifs with hx
    · exact Subtype.ext (even_span_zero p hx x.property).symm
    · rfl
  right_inv x := by
    cases x with
    | inl x => simp only [Sum.elim, dif_neg x.property.2]; rfl
    | inr x =>
      cases x
      simp only [Sum.elim, dif_pos (Submodule.zero_mem _)]

private theorem even_extension_card {j : ℕ} (p : GramTuple W (2*j) (pairedGram (2*j))) :
    Fintype.card (NextGramRow p.val 0) = 4^Fintype.card W / 2^(2*j) - 1 := by
  have hc := Fintype.card_congr (evenFiberSplit p)
  rw [Fintype.card_sum, Fintype.card_unit, pairing_fiber_card p.val p.property.1] at hc
  omega

private theorem even_next (j : ℕ) : nextGramColumn (pairedGram (2*j+1)) = 0 := by
  funext i
  have hi := i.isLt
  have hn : i.val/2 ≠ j := by omega
  simp [nextGramColumn, pairedGram, hn]

private theorem odd_last_radical (j : ℕ) (i : Fin (2*j+1)) :
    pairedGram (2*j+1) (Fin.last (2*j)) i = 0 := by
  have hi := i.isLt
  have hn : ¬((2*j)/2 = i.val/2 ∧ (2*j)%2 ≠ i.val%2) := by omega
  simpa only [pairedGram, Fin.val_last] using if_neg (α:=ZMod 2) hn

private theorem odd_next_last (j : ℕ) :
    nextGramColumn (pairedGram (2*j+1+1)) (Fin.last (2*j)) = 1 := by
  have he : (2*j)/2 = (2*j+1)/2 ∧ (2*j)%2 ≠ (2*j+1)%2 := by omega
  simpa only [nextGramColumn, pairedGram, Fin.val_castSucc, Fin.val_last] using
    if_pos (α:=ZMod 2) he

/-- The pending first axis of the new pair is orthogonal to the old span.
Pairing to one with it therefore certifies independence of its partner. -/
private theorem odd_column_outside {j : ℕ}
    (p : GramTuple W (2*j+1) (pairedGram (2*j+1))) {x : BinaryLabel W}
    (hx : pairingMap p.val x = nextGramColumn (pairedGram (2*j+1+1))) :
    x ∉ Submodule.span (ZMod 2) (Set.range p.val) := by
  intro hs
  have hz : Submodule.span (ZMod 2) (Set.range p.val) ≤
      LinearMap.ker (labelPairing (p.val (Fin.last (2*j)))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change labelPairing (p.val (Fin.last (2*j))) (p.val i) = 0
    rw [p.property.2, odd_last_radical]
  have hzero := hz hs
  rw [LinearMap.mem_ker] at hzero
  have hlast := congrFun hx (Fin.last (2*j))
  change labelPairing (p.val (Fin.last (2*j))) x = _ at hlast
  rw [hzero, odd_next_last] at hlast
  exact zero_ne_one hlast

private theorem odd_extension_card {j : ℕ}
    (p : GramTuple W (2*j+1) (pairedGram (2*j+1))) :
    Fintype.card (NextGramRow p.val (nextGramColumn (pairedGram (2*j+1+1)))) =
      4^Fintype.card W / 2^(2*j+1) := by
  let e : NextGramRow p.val (nextGramColumn (pairedGram (2*j+1+1))) ≃
      {x : BinaryLabel W // pairingMap p.val x = nextGramColumn (pairedGram (2*j+1+1))} :=
    ⟨fun x => ⟨x.val, x.property.1⟩, fun x => ⟨x.val, x.property, odd_column_outside p x.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, pairing_fiber_card p.val p.property.1]

private theorem paired_frame_step (d B : ℕ)
    (hB : ∀ p : GramTuple W d (pairedGram d),
      Fintype.card (NextGramRow p.val (nextGramColumn (pairedGram (d+1)))) = B) :
    Fintype.card (GramTuple W (d+1) (pairedGram (d+1))) =
      Fintype.card (GramTuple W d (pairedGram d)) * B := by
  have hc := (Fintype.card_congr (gram_tuple_snoc_equiv (W:=W) (pairedGram (d+1))
    (pairedGram_alternating (d+1)))).symm
  change Fintype.card (GramTuple W (d+1) (pairedGram (d+1))) =
    Fintype.card (Σ p : GramTuple W d (pairedGram d),
      NextGramRow p.val (nextGramColumn (pairedGram (d+1)))) at hc
  rw [hc, Fintype.card_sigma]
  simp [hB]

private theorem paired_frame_zero : Fintype.card (GramTuple W 0 (pairedGram 0)) = 1 := by
  let p : GramTuple W 0 (pairedGram 0) :=
    ⟨Fin.elim0, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
  letI : Unique (GramTuple W 0 (pairedGram 0)) :=
    ⟨⟨p⟩, fun q => Subtype.ext (funext fun i => Fin.elim0 i)⟩
  exact Fintype.card_unique

private theorem paired_frame_count (h : ℕ) :
    Fintype.card (GramTuple W (2*h) (pairedGram (2*h))) =
      ∏ j ∈ Finset.range h, ((4^Fintype.card W / 2^(2*j) - 1) * (4^Fintype.card W / 2^(2*j+1))) := by
  induction h with
  | zero => simpa only [Nat.mul_zero, Finset.range_zero, Finset.prod_empty] using paired_frame_zero (W:=W)
  | succ h ih =>
    have he := paired_frame_step (W:=W) (2*h) (4^Fintype.card W / 2^(2*h) - 1) (fun p => by
      rw [even_next]; exact even_extension_card p)
    have ho := paired_frame_step (W:=W) (2*h+1) (4^Fintype.card W / 2^(2*h+1)) odd_extension_card
    rw [show 2*(h+1) = 2*h+1+1 by omega, ho, he, ih, Finset.prod_range_succ, Nat.mul_assoc]

private def pairAxes (h : ℕ) : Fin (2*h) ≃ Bool × Fin h :=
  (finCongr (Nat.mul_comm 2 h)).trans
    (finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv).trans (Equiv.prodComm _ _)))

private theorem pairAxes_gram (h : ℕ) (i j : Fin (2*h)) :
    axisGram (pairAxes h i) (pairAxes h j) = pairedGram (2*h) i j := by
  unfold axisGram pairedGram
  have he : ((pairAxes h i).2 = (pairAxes h j).2 ∧ (pairAxes h i).1 ≠ (pairAxes h j).1) ↔
      (i.val/2 = j.val/2 ∧ i.val%2 ≠ j.val%2) := by
    simp [pairAxes, Fin.ext_iff]
  exact if_congr he rfl rfl

private def pairReindex (h : ℕ) :
    GramTuple W (2*h) (hyperbolicGram h) ≃ GramTuple W (2*h) (pairedGram (2*h)) := by
  let e := (pairAxes h).trans (hyperbolicIndex h).symm
  have he (i j) : hyperbolicGram h (e i) (e j) = pairedGram (2*h) i j := by
    simpa [e, hyperbolicGram] using pairAxes_gram h i j
  refine ⟨fun p => ⟨p.val ∘ e, p.property.1.comp _ e.injective, fun i j =>
    (p.property.2 (e i) (e j)).trans (he i j)⟩,
    fun p => ⟨p.val ∘ e.symm, p.property.1.comp _ e.symm.injective, fun i j => ?_⟩, ?_, ?_⟩
  · have hh := he (e.symm i) (e.symm j)
    simpa using (p.property.2 (e.symm i) (e.symm j)).trans hh.symm
  · intro p
    apply Subtype.ext
    funext i
    simp
  · intro p
    apply Subtype.ext
    funext i
    simp

/-- The exact cardinality of the ordered hyperbolic frames in the native
binary Pauli label space, in the same Gram convention as the Clifford orbit
theorems. Each displayed product term counts one ordered pair. -/
theorem hyperbolic_frame_count (h : ℕ) :
    Fintype.card (GramTuple W (2*h) (hyperbolicGram h)) =
     ∏ j ∈ Finset.range h, ((4^Fintype.card W / 2^(2*j) - 1) * (4^Fintype.card W / 2^(2*j+1))) :=
  (Fintype.card_congr (pairReindex h)).trans (paired_frame_count h)

#print axioms hyperbolic_frame_count

end SixBirdsBH.Limits.IslandCriticalFrameCount
