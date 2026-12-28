import SixBirdsBH.Limits.Hiddenness.NativeBinReturn
import SixBirdsBH.Limits.RecoveryFailure.Static

/-!
SOURCE CONSTRUCTION ONLY; the primary agent owns the compiler receipt.

One retained native history supplies every clock and both original catalogue
lenses. Outside the declared row window, each endpoint of the one-step row
is a far cut for both reference sizes. Consequently positive original CD
there requires an actual far-cut bin mismatch on some original catalogue
member. The final finite assembly explicitly assumes per-cell estimates;
it does NOT supply the strict high-moment source estimate or claim the
strict hiddenness-window theorem unconditionally.
-/

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Limits.Hiddenness.NativeWindowReturn
attribute [local instance] Classical.propDecidable

open SixBirdsBH.Evaporation
open NativeWordSource NativeRows NativeBinReturn
open SixBirdsBH.Limits.EarlyClassical (eventMass)
open SixBirdsBH.Limits.UniformPurity (finite_event_mass_mono)

def FarCut (N ell w : ℕ) (c : EvaporationClock N) : Prop :=
  2*c.val+2*w ≤ N+ell ∨ N+ell+2*w ≤ 2*c.val

def OutsideRow (N m w : ℕ) (c : EvaporationClock N) : Prop :=
  2*c.val+2*w+m+2 ≤ N ∨ N+2*w+m+2 ≤ 2*c.val

/-- The row window has the two-clock and two-reference slack required by
the original absorbing host. No independence or entropy argument occurs. -/
theorem outside_nonterminal_far (N m w : ℕ) (c : EvaporationClock N)
    (hc : c.val<N) (ho : OutsideRow N m w c) :
    FarCut N 0 w c ∧ FarCut N 0 w (nextClock c) ∧
    FarCut N m w c ∧ FarCut N m w (nextClock c) := by
  have hn := nextClock_emission c hc
  unfold OutsideRow at ho
  unfold FarCut
  rcases ho with he | hl
  · exact ⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩
  · exact ⟨Or.inr (by omega),Or.inr (by omega),Or.inr (by omega),Or.inr (by omega)⟩

/-- Actual finite union index: clock times the full original catalogue,
separately for classical diary/formation pairs and quantum formations. -/
abbrev CutCell (N : ℕ) (D F : Type*) :=
  (EvaporationClock N × ClassicalCatalog D F) ⊕ (EvaporationClock N × (F → Bool))

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Nonempty (SixBirdsBH.Evaporation.ClassicalWires D F Z)] {n : ℕ}

theorem cutCell_card (N : ℕ) :
    Fintype.card (CutCell N D F) =
      (N+1)*(2^(Fintype.card D+Fintype.card F)+2^Fintype.card F) := by
  simp [CutCell,ClassicalCatalog,Fintype.card_fun,pow_add,Nat.mul_add]

def badCell (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (w : ℕ) (h : NativeHistory order L depth) : CutCell (n+1) D F → Prop
  | .inl (c,l) => FarCut (n+1) 0 w c ∧
      classicalIndex j hj order h c l ≠ tropicalBin (n+1) 0 j c
  | .inr (c,f) => FarCut (n+1) (Fintype.card D) w c ∧
      quantumIndex j hj order h c f ≠ tropicalBin (n+1) (Fintype.card D) j c

/-- Existence on one fixed history, with no resampling at any clock. -/
def BadFarCut (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (w : ℕ) (h : NativeHistory order L depth) : Prop :=
  ∃ i, badCell j hj order w h i

/-- Failure of strict localization for the actual original intrinsic deficits. -/
def PositiveOutside (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (w : ℕ) (h : NativeHistory order L depth) : Prop :=
  ∃ c, OutsideRow (n+1) (Fintype.card D) w c ∧
    (0<classicalCD j hj order h c ∨ 0<quantumCD j hj order h c)

/-- Good far-cut bins earn BOTH original conditional-law deficits zero at
every outside row. The terminal row is zero by absorption alone. -/
theorem outside_zero_of_no_bad_cut (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (w : ℕ) (h : NativeHistory order L depth) (hg : ¬BadFarCut j hj order w h)
    (c : EvaporationClock (n+1)) (ho : OutsideRow (n+1) (Fintype.card D) w c) :
    classicalCD j hj order h c=0 ∧ quantumCD j hj order h c=0 := by
  by_cases ht : c.val=n+1
  · have he : c=terminalClock (n+1) := Fin.ext ht
    subst c
    exact ⟨classical_terminal_CD j hj order h,quantum_terminal_CD j hj order h⟩
  · have hc : c.val<n+1 := by have := c.isLt; omega
    rcases outside_nonterminal_far (n+1) (Fintype.card D) w c hc ho with
      ⟨hC,hCN,hQ,hQN⟩
    have hCc : ∀ l, classicalIndex j hj order h c l=tropicalBin (n+1) 0 j c := by
      intro l
      by_contra hn
      exact hg ⟨Sum.inl (c,l),hC,hn⟩
    have hCn : ∀ l, classicalIndex j hj order h (nextClock c) l=
        tropicalBin (n+1) 0 j (nextClock c) := by
      intro l
      by_contra hn
      exact hg ⟨Sum.inl (nextClock c,l),hCN,hn⟩
    have hQc : ∀ f, quantumIndex j hj order h c f=
        tropicalBin (n+1) (Fintype.card D) j c := by
      intro f
      by_contra hn
      exact hg ⟨Sum.inr (c,f),hQ,hn⟩
    have hQn : ∀ f, quantumIndex j hj order h (nextClock c) f=
        tropicalBin (n+1) (Fintype.card D) j (nextClock c) := by
      intro f
      by_contra hn
      exact hg ⟨Sum.inr (nextClock c,f),hQN,hn⟩
    exact ⟨(classical_same_bins_return j hj order h c _ _ hCc hCn).2.2.2,
      (quantum_same_bins_return j hj order h c _ _ hQc hQn).2.2.2⟩

theorem positive_outside_implies_bad_cut (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (w : ℕ) (h : NativeHistory order L depth) (hp : PositiveOutside j hj order w h) :
    BadFarCut j hj order w h := by
  by_contra hg
  rcases hp with ⟨c,ho,hp⟩
  have hz := outside_zero_of_no_bad_cut j hj order w h hg c ho
  rcases hp with hp | hp
  · rw [hz.1] at hp
    exact (lt_irrefl 0) hp
  · rw [hz.2] at hp
    exact (lt_irrefl 0) hp

/-- Actual native-source union bound. No independence across cells is needed. -/
theorem bad_far_cut_union_bound (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ) (w : ℕ) :
    eventMass (nativeHistoryLaw order L depth) (BadFarCut j hj order w) ≤
      ∑ i : CutCell (n+1) D F,
        eventMass (nativeHistoryLaw order L depth) (fun h => badCell j hj order w h i) := by
  have hu := RecoveryFailure.finite_union_bound (nativeHistoryLaw order L depth)
    (fun h i => badCell j hj order w h i)
  change eventMass (nativeHistoryLaw order L depth) (BadFarCut j hj order w) ≤
    ∑ i : CutCell (n+1) D F,
      eventMass (nativeHistoryLaw order L depth) (fun h => badCell j hj order w h i) at hu
  exact hu

theorem positive_outside_union_bound (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ) (w : ℕ) :
    eventMass (nativeHistoryLaw order L depth) (PositiveOutside j hj order w) ≤
      ∑ i : CutCell (n+1) D F,
        eventMass (nativeHistoryLaw order L depth) (fun h => badCell j hj order w h i) := by
  exact (finite_event_mass_mono (nativeHistoryLaw order L depth) _ _
    (fun h hp => positive_outside_implies_bad_cut j hj order w h hp)).trans
    (bad_far_cut_union_bound j hj order L depth w)

/-- INTERMEDIATE finite assembly only: the per-cell source estimates below
are still explicit premises. A native high-moment theorem must earn them
with enough decay to pay this full all-catalogue union. -/
theorem positive_outside_cell_estimates (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ) (w : ℕ)
    (eC : EvaporationClock (n+1) → ClassicalCatalog D F → ℝ)
    (eQ : EvaporationClock (n+1) → (F → Bool) → ℝ)
    (hC : ∀ c l, FarCut (n+1) 0 w c →
      eventMass (nativeHistoryLaw order L depth) (fun h =>
        classicalIndex j hj order h c l ≠ tropicalBin (n+1) 0 j c) ≤ eC c l)
    (hQ : ∀ c f, FarCut (n+1) (Fintype.card D) w c →
      eventMass (nativeHistoryLaw order L depth) (fun h =>
        quantumIndex j hj order h c f ≠ tropicalBin (n+1) (Fintype.card D) j c) ≤ eQ c f) :
    eventMass (nativeHistoryLaw order L depth) (PositiveOutside j hj order w) ≤
      (∑ c, ∑ l, if FarCut (n+1) 0 w c then eC c l else 0) +
      (∑ c, ∑ f, if FarCut (n+1) (Fintype.card D) w c then eQ c f else 0) := by
  apply (positive_outside_union_bound j hj order L depth w).trans
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro c _
    apply Finset.sum_le_sum
    intro l _
    by_cases hf : FarCut (n+1) 0 w c
    · simpa only [badCell,hf,true_and,if_true] using hC c l hf
    · simp [badCell,hf,eventMass]
  · apply Finset.sum_le_sum
    intro c _
    apply Finset.sum_le_sum
    intro f _
    by_cases hf : FarCut (n+1) (Fintype.card D) w c
    · simpa only [badCell,hf,true_and,if_true] using hQ c f hf
    · simp [badCell,hf,eventMass]

/-- A transparent coarse cardinal bound on exactly the same finite union.
This is conditional finite assembly, not a newly supplied strict source law. -/
theorem positive_outside_uniform_cell_bound (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (w : ℕ) (e : ℝ) (he : 0≤e)
    (hC : ∀ c l, FarCut (n+1) 0 w c →
      eventMass (nativeHistoryLaw order L depth) (fun h =>
        classicalIndex j hj order h c l ≠ tropicalBin (n+1) 0 j c) ≤ e)
    (hQ : ∀ c f, FarCut (n+1) (Fintype.card D) w c →
      eventMass (nativeHistoryLaw order L depth) (fun h =>
        quantumIndex j hj order h c f ≠ tropicalBin (n+1) (Fintype.card D) j c) ≤ e) :
    eventMass (nativeHistoryLaw order L depth) (PositiveOutside j hj order w) ≤
      (((n+2)*(2^(Fintype.card D+Fintype.card F)+2^Fintype.card F) : ℕ) : ℝ)*e := by
  apply (positive_outside_union_bound j hj order L depth w).trans
  have hcell (i : CutCell (n+1) D F) :
      eventMass (nativeHistoryLaw order L depth) (fun h => badCell j hj order w h i) ≤ e := by
    rcases i with ⟨c,l⟩ | ⟨c,f⟩
    · by_cases hf : FarCut (n+1) 0 w c
      · simpa only [badCell,hf,true_and] using hC c l hf
      · simpa [badCell,hf,eventMass] using he
    · by_cases hf : FarCut (n+1) (Fintype.card D) w c
      · simpa only [badCell,hf,true_and] using hQ c f hf
      · simpa [badCell,hf,eventMass] using he
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hcell i)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cutCell_card] using hs

#print axioms FarCut
#print axioms OutsideRow
#print axioms outside_nonterminal_far
#print axioms CutCell
#print axioms cutCell_card
#print axioms badCell
#print axioms BadFarCut
#print axioms PositiveOutside
#print axioms outside_zero_of_no_bad_cut
#print axioms positive_outside_implies_bad_cut
#print axioms bad_far_cut_union_bound
#print axioms positive_outside_union_bound
#print axioms positive_outside_cell_estimates
#print axioms positive_outside_uniform_cell_bound

end SixBirdsBH.Limits.Hiddenness.NativeWindowReturn
