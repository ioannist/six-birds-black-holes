import SixBirdsBH.AllSixFinite.Schedule
import SixBirdsBH.Closure.Exact
import SixBirdsBH.Closure.SourceIndependence.ZeroCodeScope
import SixBirdsBH.Closure.SourceIndependence.RainbowFiveRecovery
import SixBirdsBH.Recovery.InputKernel.Decision
import SixBirdsBH.Recovery.InputKernel.CollisionCounts
import SixBirdsBH.Adequacy.RecoveryBridge
import SixBirdsBH.Adequacy.Petz
import SixBirdsBH.Access.IslandGrowth
import SixBirdsBH.Decoding.NativeClassicalOutput.Basis

noncomputable section
open scoped BigOperators Matrix Kronecker InnerProductSpace ComplexOrder

namespace SixBirdsBH.AllSixFinite

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Recovery.InputKernel SixBirdsBH.Recovery.InputKernel.Decision
open SixBirdsBH.Recovery.CollisionBridge SixBirdsBH.Recovery.CollisionCounts
open SixBirdsBH.Decoding SixBirdsBH.Instruments
open SixBirdsBH.Closure
open SixBirdsBH.Decoding.PartialCutCoherentCompiler
open SixBirdsBH.Limits.Depth.NativeDepthMinimum
open SixBirdsBH.Access

set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

def sourceDiary : Physical := .inl 0

def recoveryInterior (t : EvaporationClock 5) : Finset Physical :=
  if t.val < 3 then {sourceDiary} else ∅

theorem recovery_interior_legal (t : EvaporationClock 5) :
    LegalInterior (order := sourceOrder) t (recoveryInterior t) := by
  unfold recoveryInterior
  split_ifs with h
  · intro p hp
    rw [Finset.mem_singleton.mp hp]
    change t.val ≤ 2
    omega
  · simp [LegalInterior]

theorem recovery_interior_card (t : EvaporationClock 5) :
    (recoveryInterior t).card = if t.val < 3 then 1 else 0 := by
  unfold recoveryInterior
  split_ifs <;> simp

open SixBirdsBH.Decoding.PartialCut in
private theorem native_diary_binary (t : EvaporationClock 5) (p : BinaryLabel Physical) :
    ((wordBinary (sourceSchedule.compiled t.val) p).1 sourceDiary,
      (wordBinary (sourceSchedule.compiled t.val) p).2 sourceDiary) =
      if t.val = 0 then (p.1 sourceDiary, p.2 sourceDiary)
      else (p.2 sourceDiary, p.1 sourceDiary) := by
  rw [source_compiled,compiled_eq]
  have hi : initialWord.map (CliffordGate.map sourceOrder.symm.toEmbedding) =
      [.single .h (.inr (.inr 0)), .cx (.inr (.inr 0)) (.inr (.inr 1)) (by decide),
        .single .h (.inr (.inl 0)), .cx (.inr (.inl 0)) (.inr (.inl 1)) (by decide),
        .single .h (.inl 0)] := rfl
  have hs : secondWord.map (CliffordGate.map sourceOrder.symm.toEmbedding) =
      [.cx (.inr (.inr 1)) (.inr (.inl 0)) (by decide), .single .h (.inr (.inr 1))] := rfl
  have hl : lateWord.map (CliffordGate.map sourceOrder.symm.toEmbedding) =
      [.single .h (.inr (.inl 1)), .single .s (.inr (.inl 1))] := rfl
  fin_cases t <;> simp [hi, hs, hl, List.map_append, wordBinary, LinearEquiv.trans_apply,
    gateBinary_formula, gateBinaryFormula, sourceDiary]

private theorem selected_coherent_check (t : EvaporationClock 5) :
    checkNoBadQ (sourceSchedule.compiled t.val)
      (accessSet (order := sourceOrder) t (recoveryInterior t)) = true := by
  apply (checkNoBadQ_true _ _).mpr
  intro v hv d
  have hd : sourceDiary ∈ accessSet (order := sourceOrder) t (recoveryInterior t) := by
    fin_cases t <;> decide
  have hh := ((coordinateKernel_iff _ _ _).mpr hv).2 sourceDiary hd
  have he := native_diary_binary t v
  fin_cases d
  change v.1 sourceDiary = 0 ∧ v.2 sourceDiary = 0
  split_ifs at he with ht
  · exact ⟨(congrArg Prod.fst he).symm.trans hh.1,(congrArg Prod.snd he).symm.trans hh.2⟩
  · exact ⟨(congrArg Prod.snd he).symm.trans hh.2,(congrArg Prod.fst he).symm.trans hh.1⟩

private theorem early_exterior_classical_check (t : EvaporationClock 5) (ht : t.val < 3) :
    checkNoBadC (sourceSchedule.compiled t.val)
      (accessSet (order := sourceOrder) t ∅) = false := by
  let v : BinaryLabel Physical := (fun q => if q = sourceDiary then 1 else 0, 0)
  have hv : coordinateKernel (sourceSchedule.compiled t.val)
      (accessSet (order := sourceOrder) t ∅) v := by
    fin_cases t <;> first | decide | norm_num at ht
  apply (checkNoBadC_false _ _).mpr
  intro h
  have hh := h v ((coordinateKernel_iff _ _ _).mp hv) 0
  change (1 : ZMod 2) = 0 at hh
  exact (by decide : (1 : ZMod 2) ≠ 0) hh


private theorem smaller_classical_check (t : EvaporationClock 5)
    (J : Finset Physical) (hj : J.card < (recoveryInterior t).card) :
    checkNoBadC (sourceSchedule.compiled t.val) (accessSet (order := sourceOrder) t J) =
      false := by
  rw [recovery_interior_card] at hj
  split_ifs at hj with ht
  · rw [Finset.card_eq_zero.mp (show J.card = 0 by omega)]
    exact early_exterior_classical_check t ht
  · omega

theorem recovery_budgets (t : EvaporationClock 5) :
    descriptiveBudget sourceSchedule t = (![1,1,1,0,0,0] t : ℕ) ∧
    operationalBudget sourceSchedule t = (![1,1,1,0,0,0] t : ℕ) ∧
    coherentBudget sourceSchedule t = (![1,1,1,0,0,0] t : ℕ) := by
  have yesQ := (checkNoBadQ_true _ _).mp (selected_coherent_check t)
  have hc := original_classical_minimum sourceSchedule t (recoveryInterior t)
    (recovery_interior_legal t) ((checkNoBadC_true _ _).mpr (noBadQ_implies_noBadC _ _ yesQ))
    (fun J _ hj => smaller_classical_check t J hj)
  have hq := original_coherent_minimum sourceSchedule t (recoveryInterior t)
    (recovery_interior_legal t) (selected_coherent_check t) (by
      intro J _ hj
      apply (checkNoBadQ_false _ _).mpr
      exact fun h => (checkNoBadC_false _ _).mp (smaller_classical_check t J hj)
        (noBadQ_implies_noBadC _ _ h))
  have card : (recoveryInterior t).card = (![1,1,1,0,0,0] t : ℕ) := by
    fin_cases t <;> decide
  rw [card] at hc hq
  exact ⟨hc.1, hc.2, hq⟩

theorem coherent_collapse_eq_three : coherentCollapseTime sourceSchedule = 3 := by
  have late : coherentBudget sourceSchedule (3 : EvaporationClock 5) = 0 :=
    (recovery_budgets 3).2.2
  have early : coherentBudget sourceSchedule (2 : EvaporationClock 5) = 1 :=
    (recovery_budgets 2).2.2
  have hle := (coherentBudget_zero_iff_after_collapse sourceSchedule 3).mp late
  have hgt : ¬coherentCollapseTime sourceSchedule ≤ 2 := by
    intro h
    have hz := (coherentBudget_zero_iff_after_collapse sourceSchedule 2).mpr h
    rw [early] at hz
    contradiction
  change coherentCollapseTime sourceSchedule ≤ 3 at hle
  omega

private theorem early_collisions (t : EvaporationClock 5) (ht : t.val < 3) :
    ∀ x : Catalog (Fin 1) (Fin 2),
      x ∈ collisionSpace (sourceSchedule.compiled t.val)
        (accessSet (order := sourceOrder) t ∅) := by
  intro x
  let v : BinaryLabel Physical :=
    (Sum.elim x.1 (Sum.elim x.2 0),
      fun p => if t.val = 2 ∧ p = Sum.inr (Sum.inl (1 : Fin 2)) then x.2 0 else 0)
  change ∃ v ∈ recoveryKernel _ _, catalogProjection v = x
  refine ⟨v, (coordinateKernel_iff _ _ _).mp ?_, rfl⟩
  dsimp only [v]
  revert x
  fin_cases t <;> first | decide | norm_num at ht

theorem exterior_split_pair_count (t : EvaporationClock 5) :
    splitPairCount sourceSchedule t ∅ = (![16,16,16,0,0,0] t : ℕ) := by
  by_cases ht : t.val < 3
  · have htop : collisionSpace (sourceSchedule.compiled t.val)
        (accessSet (order := sourceOrder) t ∅) = ⊤ :=
      eq_top_iff.mpr (fun x _ => early_collisions t ht x)
    have hdim : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Catalog (Fin 1) (Fin 2))) = 3 := by
      rw [finrank_top, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card]
      decide
    have hrange : LinearMap.range
        (diaryProjection (⊤ : Submodule (ZMod 2) (Catalog (Fin 1) (Fin 2)))) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro x
      exact ⟨⟨(x,0), Submodule.mem_top⟩, rfl⟩
    rw [actual_splitPairCount_formula, htop, hdim, hrange, finrank_top,
      Module.finrank_fintype_fun_eq_card]
    fin_cases t <;> first | decide | norm_num at ht
  · have hz : descriptiveBudget sourceSchedule t = 0 := by
      have hh := (recovery_budgets t).1
      rw [hh]
      fin_cases t <;> first | rfl | norm_num at ht
    have hc := (descriptiveBudget_zero_iff sourceSchedule t).mp hz
    haveI : IsEmpty (OrderedSplit sourceSchedule t ∅) := ⟨fun p => p.property.1
      (by
        exact (coefficientEquiv (Fin 1)).injective
          (hc (coefficientEquiv (Fin 1) p.val.1.1, coefficientEquiv (Fin 2) p.val.1.2)
            (coefficientEquiv (Fin 1) p.val.2.1, coefficientEquiv (Fin 2) p.val.2.2)
            p.property.2))⟩
    unfold splitPairCount
    simp only [Fintype.card_eq_zero]
    fin_cases t <;> first | rfl | norm_num at ht

open Adequacy in
theorem physical_encoded_metric (t : EvaporationClock 5)
    (v : HS.TracelessSpace DiaryBasis) :
    ‖encodingEquiv sourceSchedule t v‖ ^ 2 = (1/4 : ℝ) * ‖v‖ ^ 2 := by
  have hc : Fintype.card (Fin 2 → Bool) = 4 := by decide
  have h := P2OriginalCanonicalMetric.canonical_encodingEquiv_inner sourceSchedule t v v
  rw [hc, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  norm_num at h
  exact h

open Adequacy in
theorem physical_xi_late (t : EvaporationClock 5) (ht : 3 ≤ t.val) :
    physicalXi sourceSchedule t ∅ = 0 := by
  apply coherent_zero_budget_zero_physicalXi
  apply (coherentBudget_zero_iff_after_collapse sourceSchedule t).mpr
  rwa [coherent_collapse_eq_three]

theorem matrix_unit_co_growth (t : EvaporationClock 5) (f : Fin 2 → Bool)
    (i j : DiaryBasis) :
    krausMap (conditionedAccessChannel sourceSchedule t ∅ f).op (Matrix.single i j 1) =
      krausMap (IslandGrowth.radiationEvolution sourceSchedule t ∅).op
        (krausMap (diaryPreparationChannel (D := Fin 1) (Z := Fin 2) f).op
          (Matrix.single i j 1)) :=
  (actual_finite_island_growth_return sourceSchedule).1 t ∅ f _

open P2OriginalCompletedRecovery Adequacy.OriginalPetz in
theorem completed_petz_matrix_unit (t : EvaporationClock 5) (ht : 3 ≤ t.val)
    (f : Fin 2 → Bool) (i j : DiaryBasis) :
    krausMap (originalCompletedFamily sourceSchedule t ∅).op
      (krausMap (conditionedAccessChannel sourceSchedule t ∅ f).op (Matrix.single i j 1)) =
        Matrix.single i j 1 :=
  (original_P2_Petz_public_return.{0, 0, 0, 0, 0} sourceSchedule t ∅).2.2.2.2.2.2.2.2.1
    (physical_xi_late t ht) f _

section PhysicalProduct

private abbrev Spectator := Fin 2 ⊕ Fin 2

private def spectatorBasisChart : SpectatorBasis ≃ Basis Spectator :=
  (Equiv.prodComm _ _).trans (sumBasisEquiv (Fin 2) (Fin 2)).symm

private def originalProductChart :
    (Basis Physical × Basis (Fin 1 ⊕ Fin 2)) ≃
      ((Basis Spectator × PairBasis) × (DiaryBasis × DiaryBasis)) where
  toFun p := ((fun q => p.1 (.inr q), fun q => p.2 (.inr q)),
    (fun q => p.1 (.inl q), fun q => p.2 (.inl q)))
  invFun p := (Sum.elim p.2.1 p.1.1, Sum.elim p.2.2 p.1.2)
  left_inv p := by apply Prod.ext <;> funext q <;> cases q <;> rfl
  right_inv _ := rfl

private def purifiedSpectator (t : EvaporationClock 5) : Density (Basis Spectator × PairBasis) :=
  (spectatorEvolution (bellDensity PairBasis) t).reindex
    (Equiv.prodCongr spectatorBasisChart (Equiv.refl _))

private def purifiedDiaryPair (t : EvaporationClock 5) : Density (DiaryBasis × DiaryBasis) :=
  diaryEvolution (bellDensity DiaryBasis) t

private theorem coherent_original_product (t : EvaporationClock 5) :
    (sourceSchedule.state coherentInitial t.val).reindex originalProductChart =
      (purifiedSpectator t).tensor (purifiedDiaryPair t) := by
  have hc : originalProductChart = (coherentPlacement.trans (spectatorChart refFormation)).trans
      (Equiv.prodCongr (Equiv.prodCongr spectatorBasisChart (Equiv.refl _)) (Equiv.refl _)) := by
    apply Equiv.ext
    intro x
    apply Prod.ext <;> apply Prod.ext <;> funext q
    · rcases q with q | q <;> fin_cases q <;> rfl
    all_goals fin_cases q <;> rfl
  rw [hc, ← density_reindex_trans, ← density_reindex_trans, coherent_state_placement,
    quantum_purified_state_blocks]
  apply density_ext
  rfl

private def spectatorSelected (A : Finset Physical) : Finset Spectator :=
  Finset.univ.filter (fun q => Sum.inr q ∈ A)

private theorem mem_spectatorSelected (A : Finset Physical) (q : Spectator) :
    q ∈ spectatorSelected A ↔ Sum.inr q ∈ A := by simp [spectatorSelected]

private def spectatorCut (A : Finset Physical) :
    (Basis Spectator × PairBasis) ≃
      (Basis (Selected (spectatorSelected A)) × (Basis (Unselected (spectatorSelected A)) × PairBasis)) :=
  (Equiv.prodCongr (physicalSelectionChart (spectatorSelected A)) (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _)

private def splitSpectator (A : Finset Physical) (t : EvaporationClock 5) :=
  (purifiedSpectator t).reindex (spectatorCut A)

private def selectedSpectatorBasis (A : Finset Physical) (a : Basis (Selected A)) :
    Basis (Selected (spectatorSelected A)) :=
  fun q => a ⟨.inr q.val, (mem_spectatorSelected A q.val).mp q.property⟩

private def unselectedSpectatorBasis (A : Finset Physical) (b : Basis (Unselected A)) :
    Basis (Unselected (spectatorSelected A)) :=
  fun q => b ⟨.inr q.val, fun h => q.property ((mem_spectatorSelected A q.val).mpr h)⟩

private theorem all_diary_membership (A : Finset Physical) (d : Fin 1) :
    (Sum.inl d ∈ A) = (sourceDiary ∈ A) := by fin_cases d; rfl

private def earlyAccessBasis (A : Finset Physical) (h : sourceDiary ∉ A) :
    Basis (Selected A) ≃ Basis (Selected (spectatorSelected A)) where
  toFun := selectedSpectatorBasis A
  invFun a
    | ⟨.inl d, hd⟩ => False.elim (h ((all_diary_membership A d) ▸ hd))
    | ⟨.inr s, hs⟩ => a ⟨s, (mem_spectatorSelected A s).mpr hs⟩
  left_inv a := by
    funext q
    rcases q with ⟨q,hq⟩
    cases q with
    | inl d => exact (h ((all_diary_membership A d) ▸ hq)).elim
    | inr s => rfl
  right_inv a := by funext q; rfl

private def earlyHoleBasis (A : Finset Physical) (h : sourceDiary ∉ A) :
    Basis (Unselected A) ≃ (DiaryBasis × Basis (Unselected (spectatorSelected A))) where
  toFun b := (fun d => b ⟨.inl d, (all_diary_membership A d).symm ▸ h⟩,
    unselectedSpectatorBasis A b)
  invFun b
    | ⟨.inl d, _⟩ => b.1 d
    | ⟨.inr s, hn⟩ => b.2 ⟨s, fun hs => hn ((mem_spectatorSelected A s).mp hs)⟩
  left_inv b := by funext q; rcases q with ⟨q,hq⟩; cases q <;> rfl
  right_inv b := by apply Prod.ext <;> funext q <;> rfl

private def lateAccessBasis (A : Finset Physical) (h : sourceDiary ∈ A) :
    Basis (Selected A) ≃ (DiaryBasis × Basis (Selected (spectatorSelected A))) where
  toFun a := (fun d => a ⟨.inl d, (all_diary_membership A d).symm ▸ h⟩,
    selectedSpectatorBasis A a)
  invFun a
    | ⟨.inl d, _⟩ => a.1 d
    | ⟨.inr s, hs⟩ => a.2 ⟨s, (mem_spectatorSelected A s).mpr hs⟩
  left_inv a := by funext q; rcases q with ⟨q,hq⟩; cases q <;> rfl
  right_inv a := by apply Prod.ext <;> funext q <;> rfl

private def lateHoleBasis (A : Finset Physical) (h : sourceDiary ∈ A) :
    Basis (Unselected A) ≃ Basis (Unselected (spectatorSelected A)) where
  toFun := unselectedSpectatorBasis A
  invFun b
    | ⟨.inl d, hd⟩ => False.elim (hd ((all_diary_membership A d).symm ▸ h))
    | ⟨.inr s, hn⟩ => b ⟨s, fun hs => hn ((mem_spectatorSelected A s).mp hs)⟩
  left_inv b := by
    funext q
    rcases q with ⟨q,hq⟩
    cases q with
    | inl d => exact (hq ((all_diary_membership A d).symm ▸ h)).elim
    | inr s => rfl
  right_inv b := by funext q; rfl

private def refDiary (t : EvaporationClock 5) : Density (DiaryBasis × DiaryBasis) :=
  (purifiedDiaryPair t).reindex (Equiv.prodComm _ _)

private theorem diary_ref_marginal (t : EvaporationClock 5) :
    (refDiary t).marginalRight = maximallyMixed DiaryBasis := by
  unfold refDiary purifiedDiaryPair diaryEvolution
  rw [density_reindex_encode]
  apply density_ext
  have he : relocate (Equiv.prodComm DiaryBasis DiaryBasis)
      (diaryOperator t ⊗ₖ (1 : CMatrix DiaryBasis DiaryBasis)) =
      (1 : CMatrix DiaryBasis DiaryBasis) ⊗ₖ diaryOperator t := by
    ext x y
    exact mul_comm _ _
  let U := relocate (Equiv.prodComm DiaryBasis DiaryBasis)
    (diaryOperator t ⊗ₖ (1 : CMatrix DiaryBasis DiaryBasis))
  change partialTraceRight (U * ((bellDensity DiaryBasis).reindex
    (Equiv.prodComm DiaryBasis DiaryBasis)).matrix * Uᴴ) = _
  dsimp only [U]
  rw [he, partialTraceRight_local_isometry _ _ (diaryOperator_isometry t),
    Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  rw [bellDensity_swap]
  exact congrArg Density.matrix (bellDensity_marginal DiaryBasis)

private def clockAccess (t : EvaporationClock 5) :=
  accessSet (order := sourceOrder) t ∅

theorem diary_mem_radiation (t : EvaporationClock 5) :
    sourceDiary ∈ clockAccess t ↔ 3 ≤ t.val := by
  change sourceDiary ∈ radiationSet (order := sourceOrder) t ∪ ∅ ↔ _
  simp [radiationSet, show (sourceOrder sourceDiary).val = 2 by decide]
  omega

private def diaryAtCut (A : Finset Physical) (a : Basis (Selected A))
    (b : Basis (Unselected A)) : DiaryBasis :=
  fun d => if h : Sum.inl d ∈ A then a ⟨_,h⟩ else b ⟨_,h⟩

private theorem product_cut_entry (t : EvaporationClock 5)
    (A : Finset Physical) (r s : DiaryBasis) (a a' : Basis (Selected A))
    (b b' : Basis (Unselected A)) (f f' : PairBasis) :
    ((sourceSchedule.state coherentInitial t.val).reindex (coherentChart A)).matrix
      (r,(a,(b,f))) (s,(a',(b',f'))) =
      (splitSpectator A t).matrix (selectedSpectatorBasis A a,(unselectedSpectatorBasis A b,f))
          (selectedSpectatorBasis A a',(unselectedSpectatorBasis A b',f')) *
        (refDiary t).matrix (r,diaryAtCut A a b) (s,diaryAtCut A a' b') := by
  let full := (sourceSchedule.state coherentInitial t.val)
  have hc := coherent_original_product t
  have chart (u : DiaryBasis) (x : Basis (Selected A)) (y : Basis (Unselected A)) (z : PairBasis) :
      originalProductChart ((coherentChart A).symm (u,(x,(y,z)))) =
        ((spectatorCut A).symm (selectedSpectatorBasis A x,(unselectedSpectatorBasis A y,z)),
          (diaryAtCut A x y,u)) := by
    apply Prod.ext
    · apply Prod.ext
      · funext q
        have hmem := mem_spectatorSelected A q
        by_cases h : q ∈ spectatorSelected A
        · have hs := hmem.mp h
          simp [originalProductChart, coherentChart, spectatorCut, physicalSelectionChart,
            selectedSpectatorBasis, unselectedSpectatorBasis, h, hs]
        · have hs : Sum.inr q ∉ A := fun hq => h (hmem.mpr hq)
          simp [originalProductChart, coherentChart, spectatorCut, physicalSelectionChart,
            selectedSpectatorBasis, unselectedSpectatorBasis, h, hs]
      · rfl
    · rfl
  change full.matrix ((coherentChart A).symm (r,(a,(b,f))))
    ((coherentChart A).symm (s,(a',(b',f')))) = _
  rw [← density_reindex_symm full originalProductChart, hc]
  change ((purifiedSpectator t).tensor (purifiedDiaryPair t)).matrix
      (originalProductChart ((coherentChart A).symm (r,(a,(b,f)))))
      (originalProductChart ((coherentChart A).symm (s,(a',(b',f'))))) = _
  rw [chart,chart]
  rfl

private theorem diaryAtCut_early {A : Finset Physical} (h : sourceDiary ∉ A)
    (a : Basis (Selected A)) (b : Basis (Unselected A)) :
    diaryAtCut A a b = (earlyHoleBasis A h b).1 := by
  funext d
  simp [diaryAtCut, earlyHoleBasis, all_diary_membership, h]

private theorem diaryAtCut_late {A : Finset Physical} (h : sourceDiary ∈ A)
    (a : Basis (Selected A)) (b : Basis (Unselected A)) :
    diaryAtCut A a b = (lateAccessBasis A h a).1 := by
  funext d
  simp [diaryAtCut, lateAccessBasis, all_diary_membership, h]

private def refCut (t : EvaporationClock 5) (A : Finset Physical) :=
  referenceAccess ((sourceSchedule.state coherentInitial t.val).reindex (coherentChart A))

private theorem refCut_omitting_diary (t : EvaporationClock 5) (A : Finset Physical)
    (hn : sourceDiary ∉ A) :
    ∃ σ, refCut t A = (maximallyMixed DiaryBasis).tensor σ := by
  let ea := earlyAccessBasis A hn
  let eb := earlyHoleBasis A hn
  let spec := splitSpectator A t
  let e := Equiv.prodCongr (Equiv.refl DiaryBasis) ea
  have hprod : (refCut t A).reindex e =
      (maximallyMixed DiaryBasis).tensor spec.marginalRight := by
    apply density_ext
    ext ⟨r,a⟩ ⟨s,a'⟩
    change (∑ b : Basis (Unselected A) × PairBasis,
      ((sourceSchedule.state coherentInitial t.val).reindex (coherentChart A)).matrix
        (r,(ea.symm a,b)) (s,(ea.symm a',b))) = _
    rw [Fintype.sum_prod_type]
    simp_rw [product_cut_entry, diaryAtCut_early hn]
    rw [← eb.symm.sum_comp (fun b => ∑ f : PairBasis,
      spec.matrix (selectedSpectatorBasis A (ea.symm a),(unselectedSpectatorBasis A b,f))
        (selectedSpectatorBasis A (ea.symm a'),(unselectedSpectatorBasis A b,f)) *
        (refDiary t).matrix (r,(eb b).1) (s,(eb b).1))]
    change (∑ z : DiaryBasis × Basis (Unselected (spectatorSelected A)), ∑ f : PairBasis,
      spec.matrix (ea (ea.symm a),((eb (eb.symm z)).2,f))
        (ea (ea.symm a'),((eb (eb.symm z)).2,f)) *
        (refDiary t).matrix (r,(eb (eb.symm z)).1) (s,(eb (eb.symm z)).1)) = _
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    rw [← Fintype.sum_prod_type (fun z : Basis (Unselected (spectatorSelected A)) × PairBasis =>
      spec.matrix (a,z) (a',z))]
    change (spec.marginalRight.matrix a a') * ((refDiary t).marginalRight.matrix r s) = _
    rw [diary_ref_marginal]
    exact mul_comm _ _
  refine ⟨spec.marginalRight.reindex ea.symm, density_reindex_injective e ?_⟩
  have hh := density_reindex_symm spec.marginalRight ea.symm
  simp only [Equiv.symm_symm] at hh
  rw [hprod, tensor_reindex_pair, hh]
  rfl

open Translation.Status in
theorem early_reference_access_product (t : EvaporationClock 5) (ht : t.val < 3) :
    ∃ σ, source sourceSchedule t = (maximallyMixed DiaryBasis).tensor σ :=
  refCut_omitting_diary t (clockAccess t) (fun hd =>
    (Nat.not_le_of_lt ht) ((diary_mem_radiation t).mp hd))


private def lateSourceChart (t : EvaporationClock 5) (ht : 3 ≤ t.val) :
    (DiaryBasis × Basis (Selected (clockAccess t))) ≃
      ((DiaryBasis × DiaryBasis) × Basis (Selected (spectatorSelected (clockAccess t)))) :=
  (Equiv.prodCongr (Equiv.refl _) (lateAccessBasis _ ((diary_mem_radiation t).mpr ht))).trans
    (Equiv.prodAssoc _ _ _).symm

open Translation.Status in
private theorem late_reference_access_product (t : EvaporationClock 5) (ht : 3 ≤ t.val) :
    (source sourceSchedule t).reindex (lateSourceChart t ht) =
      (refDiary t).tensor (splitSpectator (clockAccess t) t).marginalRight := by
  let A := clockAccess t
  let hd := (diary_mem_radiation t).mpr ht
  let ea := lateAccessBasis A hd
  let eb := lateHoleBasis A hd
  let spec := splitSpectator A t
  apply density_ext
  ext ⟨⟨r,d⟩,a⟩ ⟨⟨s,e⟩,a'⟩
  change (∑ b : Basis (Unselected A) × PairBasis,
    ((sourceSchedule.state coherentInitial t.val).reindex (coherentChart A)).matrix
      (r,(ea.symm (d,a),b)) (s,(ea.symm (e,a'),b))) = _
  rw [Fintype.sum_prod_type]
  simp only [product_cut_entry t A, diaryAtCut_late (A:=A) hd]
  change (∑ b : Basis (Unselected A), ∑ f : PairBasis,
    spec.matrix ((ea (ea.symm (d,a))).2,(eb b,f)) ((ea (ea.symm (e,a'))).2,(eb b,f)) *
      (refDiary t).matrix (r,(ea (ea.symm (d,a))).1) (s,(ea (ea.symm (e,a'))).1)) = _
  rw [← eb.symm.sum_comp (fun b => ∑ f : PairBasis,
    spec.matrix ((ea (ea.symm (d,a))).2,(eb b,f))
      ((ea (ea.symm (e,a'))).2,(eb b,f)) *
      (refDiary t).matrix (r,(ea (ea.symm (d,a))).1) (s,(ea (ea.symm (e,a'))).1))]
  change (∑ b : Basis (Unselected (spectatorSelected A)), ∑ f : PairBasis,
      spec.matrix ((ea (ea.symm (d,a))).2,(eb (eb.symm b),f))
        ((ea (ea.symm (e,a'))).2,(eb (eb.symm b),f)) *
          (refDiary t).matrix (r,(ea (ea.symm (d,a))).1) (s,(ea (ea.symm (e,a'))).1)) = _
  simp only [Equiv.apply_symm_apply, ← Finset.sum_mul]
  rw [← Fintype.sum_prod_type (fun z : Basis (Unselected (spectatorSelected A)) × PairBasis =>
    spec.matrix (a,z) (a',z))]
  exact mul_comm _ _

theorem late_reference_complement_decoupled (t : EvaporationClock 5) (ht : 3 ≤ t.val) :
    Decoupled (coherentScheduleState sourceSchedule t ∅) := by
  let A := clockAccess t
  let hd := (diary_mem_radiation t).mpr ht
  let ea := lateAccessBasis A hd
  let eb := (Equiv.prodCongr (lateHoleBasis A hd) (Equiv.refl PairBasis))
  let spec := splitSpectator A t
  let σ := (spec.reindex (Equiv.prodComm _ _)).marginalRight
  let e := Equiv.prodCongr (Equiv.refl DiaryBasis) eb
  refine ⟨σ.reindex eb.symm, density_reindex_injective e ?_⟩
  have ret : (((maximallyMixed DiaryBasis).tensor (σ.reindex eb.symm)).reindex e) =
      (maximallyMixed DiaryBasis).tensor σ := by
    have hh := density_reindex_symm σ eb.symm
    simp only [Equiv.symm_symm] at hh
    rw [tensor_reindex_pair, hh]
    rfl
  rw [ret]
  apply density_ext
  ext ⟨r,b,f⟩ ⟨s,b',f'⟩
  change (∑ a : Basis (Selected A),
    ((sourceSchedule.state coherentInitial t.val).reindex (coherentChart A)).matrix
      (r,(a,((lateHoleBasis A hd).symm b,f)))
        (s,(a,((lateHoleBasis A hd).symm b',f')))) = _
  simp only [product_cut_entry t A, diaryAtCut_late (A:=A) hd]
  change (∑ a : Basis (Selected A), spec.matrix ((ea a).2,eb (eb.symm (b,f)))
    ((ea a).2,eb (eb.symm (b',f'))) *
      (refDiary t).matrix (r,(ea a).1) (s,(ea a).1)) = _
  rw [← ea.symm.sum_comp (fun a => spec.matrix ((ea a).2,eb (eb.symm (b,f)))
    ((ea a).2,eb (eb.symm (b',f'))) *
      (refDiary t).matrix (r,(ea a).1) (s,(ea a).1))]
  change (∑ x : DiaryBasis × Basis (Selected (spectatorSelected A)),
      spec.matrix ((ea (ea.symm x)).2,eb (eb.symm (b,f)))
        ((ea (ea.symm x)).2,eb (eb.symm (b',f'))) *
          (refDiary t).matrix (r,(ea (ea.symm x)).1) (s,(ea (ea.symm x)).1)) = _
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum]
  change σ.matrix (b,f) (b',f') * (refDiary t).marginalRight.matrix r s = _
  rw [diary_ref_marginal]
  exact mul_comm _ _


open SourceIndependence.ZeroCodeScope (physicalOutput)
open SourceIndependence.OneGateScope (oneWireChart oneHCode)

private def diaryWire (t : EvaporationClock 5) (ht : 3 ≤ t.val) :
    Selected (clockAccess t) :=
  ⟨sourceDiary, (diary_mem_radiation t).mpr ht⟩

private def diaryUnit : Fin 1 ≃ Unit :=
  Equiv.ofUnique _ _

private def diaryBit : DiaryBasis ≃ Basis Unit :=
  wireBasisEquiv diaryUnit

private def afterDiarySelection (A : Finset Physical) (hd : sourceDiary ∈ A) :
    Unselected ({(⟨sourceDiary,hd⟩ : Selected A)} : Finset (Selected A)) ≃
      Selected (spectatorSelected A) where
  toFun
    | ⟨⟨.inl d,hd'⟩,hne⟩ => False.elim (hne (by fin_cases d; simp [sourceDiary]))
    | ⟨⟨.inr s,hs⟩,_⟩ => ⟨s,(mem_spectatorSelected A s).mpr hs⟩
  invFun s := ⟨⟨.inr s.val,(mem_spectatorSelected A s.val).mp s.property⟩,
    by simp [sourceDiary]⟩
  left_inv p := by
    rcases p with ⟨⟨p,h⟩,hne⟩
    cases p with
    | inl d => exact (hne (by fin_cases d; simp [sourceDiary])).elim
    | inr s => rfl
  right_inv _ := rfl

private theorem ref_diary_selected (t : EvaporationClock 5) (ht : 3 ≤ t.val) :
    (physicalOutput (diaryWire t ht) (Translation.Status.source sourceSchedule t)).reindex
      (Equiv.prodCongr (Equiv.refl _) diaryBit.symm) = refDiary t := by
  classical
  let A := clockAccess t
  let q := diaryWire t ht
  let e := wireBasisEquiv (afterDiarySelection A q.property)
  let d := Equiv.prodCongr (Equiv.refl DiaryBasis) diaryBit.symm
  have hc : (referenceTraceChart DiaryBasis (oneWireChart q)).trans (Equiv.prodCongr d e) =
      lateSourceChart t ht := by
    apply Equiv.ext
    intro x
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext i
        fin_cases i
        rfl
    · funext i
      rfl
  rw [SourceIndependence.OneGateScope.physical_output_trace,
    ← density_marginal_reindex_prod _ d e, density_reindex_trans, hc,
    late_reference_access_product, density_tensor_marginal]

private theorem diary_single_gate_entry (t : EvaporationClock 5) (ht : 0 < t.val)
    (a b : DiaryBasis) :
    diaryOperator t a b = OneGate.h.matrix (a 0) (b 0) := by
  rw [diaryOperator_positive t ht, singleGate_matrix_apply]
  have h : (fun q : {w : Fin 1 // w ≠ 0} => a q.val) =
      (fun q : {w : Fin 1 // w ≠ 0} => b q.val) := by
    funext q
    exact (q.property (Subsingleton.elim _ _)).elim
  simp [h, OneGate.matrix]

private theorem ref_diary_unit_source (t : EvaporationClock 5) (ht : 3 ≤ t.val) :
    (refDiary t).reindex (Equiv.prodCongr diaryBit diaryBit) = unitQuantumSource := by
  let e := (Equiv.prodComm DiaryBasis DiaryBasis).trans (Equiv.prodCongr diaryBit diaryBit)
  let H := (PlacedGate.single .h ()).matrix
  have hH : relocate e (diaryOperator t ⊗ₖ (1 : CMatrix DiaryBasis DiaryBasis)) =
      (1 : CMatrix (Basis Unit) _) ⊗ₖ H := by
    ext ⟨r,a⟩ ⟨s,b⟩
    change diaryOperator t (diaryBit.symm a) (diaryBit.symm b) *
      (1 : CMatrix DiaryBasis DiaryBasis) (diaryBit.symm r) (diaryBit.symm s) =
      (1 : CMatrix (Basis Unit) _) r s * H a b
    simp only [diary_single_gate_entry t (by omega), Matrix.one_apply,
      diaryBit.symm.injective.eq_iff]
    have he := congrFun (congrFun (unit_placed_gate_matrix .h) (a ())) (b ())
    change H a b = OneGate.h.matrix (a ()) (b ()) at he
    rw [he]
    exact mul_comm _ _
  rw [refDiary, density_reindex_trans, purifiedDiaryPair, diaryEvolution,
    density_reindex_encode]
  change ((bellDensity DiaryBasis).reindex e).encode (relocate e _) _ = _
  have hb : (bellDensity DiaryBasis).reindex e = bellDensity (Basis Unit) := by
    rw [show e = (Equiv.prodComm DiaryBasis DiaryBasis).trans
      (Equiv.prodCongr diaryBit diaryBit) from rfl, ← density_reindex_trans,
      bellDensity_swap, bellDensity_reindex]
  rw [hb]
  let isom := local_product_isometry (1 : CMatrix (Basis Unit) _) H
    (by change (1 : CMatrix (Basis Unit) _)ᴴ * 1 = 1
        rw [Matrix.conjTranspose_one, Matrix.one_mul]) (PlacedGate.single .h ()).isometry
  have hs : (bellDensity (Basis Unit)).encode ((1 : CMatrix (Basis Unit) _) ⊗ₖ H) isom =
      unitQuantumSource := by
    rw [← isometryFamily_reference H (PlacedGate.single .h ()).isometry]
    apply density_reindex_injective (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)
    rw [unit_gate_reference_chart, bellDensity_reindex, unit_source_chart, oneTerminalSource_encoded]
    rfl
  apply density_ext
  rw [← hs]
  simp only [Density.encode, hH]

private theorem reference_reindex_family {R S I O K : Type}
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
    (M : KrausFamily I O K) (e : R ≃ S) (ρ : Density (R × I)) :
    ((M.withReference R).apply ρ).reindex (Equiv.prodCongr e (Equiv.refl O)) =
      (M.withReference S).apply (ρ.reindex (Equiv.prodCongr e (Equiv.refl I))) := by
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  change ((M.withReference R).apply ρ).matrix (e.symm r,a) (e.symm s,b) = _
  rw [M.withReference_entry, M.withReference_entry]
  rfl

private def unitReferenceSource (t : EvaporationClock 5) :
    Density (Basis Unit × Basis (Selected (clockAccess t))) :=
  (Translation.Status.source sourceSchedule t).reindex
    (Equiv.prodCongr diaryBit (Equiv.refl _))

private theorem physical_output_diary (t : EvaporationClock 5) (ht : 3 ≤ t.val) :
    physicalOutput (diaryWire t ht) (unitReferenceSource t) = unitQuantumSource := by
  let q := diaryWire t ht
  have h := congrArg (fun σ : Density _ => σ.reindex
    (Equiv.prodCongr diaryBit diaryBit)) (ref_diary_selected t ht)
  dsimp only at h
  rw [ref_diary_unit_source t ht, density_reindex_trans] at h
  have hc : (Equiv.prodCongr (Equiv.refl DiaryBasis) diaryBit.symm).trans
      (Equiv.prodCongr diaryBit diaryBit) =
      Equiv.prodCongr diaryBit (Equiv.refl (Basis Unit)) := by
    apply Equiv.ext
    intro x
    exact Prod.ext rfl (diaryBit.apply_symm_apply x.2)
  rw [hc] at h
  unfold unitReferenceSource
  rw [SourceIndependence.ZeroCodeScope.physicalOutput, ← reference_reindex_family,
    density_reindex_trans]
  rw [← h, SourceIndependence.ZeroCodeScope.physicalOutput, density_reindex_trans]
  rfl

private def diaryDecoder (t : EvaporationClock 5) (ht : 3 ≤ t.val) (cap : ℕ) :
    CoherentCircuit.Code (Selected (clockAccess t)) (Fin 1) cap 1 :=
  CoherentCircuit.ofLayers ⟨0, by omega⟩
    [singletonLayer (.single .h (diaryWire t ht))] (by simp)
      {diaryWire t ht} ((singletonWireEquiv (diaryWire t ht)).trans diaryUnit.symm)

private theorem diary_decoder_exact (t : EvaporationClock 5) (ht : 3 ≤ t.val) (cap : ℕ) :
    CoherentCircuit.ExactSuccess (diaryDecoder t ht cap)
      (Translation.Status.source sourceSchedule t) := by
  let q := diaryWire t ht
  let ρ := Translation.Status.source sourceSchedule t
  let ce := Equiv.prodCongr diaryBit diaryBit
  have h := SourceIndependence.OneGateScope.one_H_exact (cap := cap) q
    (unitReferenceSource t) (physical_output_diary t ht)
  apply (CoherentCircuit.exact_success_iff _ _).mpr
  apply density_reindex_injective ce
  rw [bellDensity_reindex]
  rw [CoherentCircuit.exact_success_iff] at h
  rw [← h]
  change ((realizedQuantum 0 (layerInstructions [singletonLayer (.single .h q)])
      {q} ρ).reindex (Equiv.prodCongr (Equiv.refl DiaryBasis)
        (wireBasisEquiv ((singletonWireEquiv q).trans diaryUnit.symm)))).reindex ce =
    (realizedQuantum 0 (layerInstructions [singletonLayer (.single .h q)])
      {q} (unitReferenceSource t)).reindex (Equiv.prodCongr (Equiv.refl (Basis Unit))
        (wireBasisEquiv (singletonWireEquiv q)))
  simp only [realized_quantum_return,unitReferenceSource,← reference_reindex_family,
    density_reindex_trans]
  congr 1

theorem one_hadamard_decoder (t : EvaporationClock 5) (ht : 3 ≤ t.val) (cap : ℕ) :
    ∃ c : CoherentCircuit.Code (Selected (clockAccess t)) (Fin 1) cap 1,
      CoherentCircuit.ExactSuccess c (Translation.Status.source sourceSchedule t) ∧
      c.val.1.1.val = 0 ∧ multiGateDepth c.val.1.2.1.val = 1 ∧
      multiGateCount c.val.1.2.1.val = 1 :=
  ⟨diaryDecoder t ht cap, diary_decoder_exact t ht cap, rfl, rfl, rfl⟩


private theorem refCut_restrict (t : EvaporationClock 5) {A B : Finset Physical}
    (h : A ⊆ B) :
    ((refCut t B).reindex (referenceTraceChart DiaryBasis (nestedChart h))).marginalRight =
      refCut t A := by
  classical
  let eB := (coherentChart (D:=Fin 1) (F:=Fin 2) (Z:=Fin 2) B).trans
    (Equiv.prodAssoc DiaryBasis (Basis (Selected B)) _).symm
  let eA := (coherentChart (D:=Fin 1) (F:=Fin 2) (Z:=Fin 2) A).trans
    (Equiv.prodAssoc DiaryBasis (Basis (Selected A)) _).symm
  let chart := referenceTraceChart DiaryBasis (nestedChart h)
  let e := Equiv.prodCongr (Equiv.refl (DiaryBasis × Basis (Selected A)))
    (nestedComplement (E := Fin 2) h)
  let split := ((Equiv.prodCongr chart
    (Equiv.refl (Basis (Unselected B) × PairBasis))).trans (Equiv.prodAssoc _ _ _))
  have hc : eB.trans (split.trans e) = eA := by
    apply Equiv.ext
    intro x
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext q
        by_cases hq : q.val ∈ B <;> simp [eB, split, e, chart, referenceTraceChart,
          coherentChart, nestedChart, nestedComplement, eA, hq]
      · rfl
  change ((((sourceSchedule.state coherentInitial t.val).reindex eB).marginalRight).reindex
      chart).marginalRight = ((sourceSchedule.state coherentInitial t.val).reindex eA).marginalRight
  rw [← density_marginal_reindex_prod _ chart (Equiv.refl _), density_marginal_assoc]
  let ρ := sourceSchedule.state coherentInitial t.val
  change ((ρ.reindex eB).reindex split).marginalRight = (ρ.reindex eA).marginalRight
  have hjoin : (((ρ.reindex eB).reindex split).reindex e) = ρ.reindex eA := by
    rw [density_reindex_trans, density_reindex_trans, hc]
  have hm := congrArg (fun σ : Density _ => σ.marginalRight) hjoin
  dsimp only [e] at hm
  rw [density_marginal_reindex_prod] at hm
  exact hm

private theorem physical_output_spectator (t : EvaporationClock 5)
    (q : Selected (clockAccess t)) (hq : q.val ≠ sourceDiary) :
    ∃ σ, physicalOutput q (unitReferenceSource t) =
      (maximallyMixed (Basis Unit)).tensor σ := by
  let B := clockAccess t
  let A : Finset Physical := {q.val}
  have h : A ⊆ B := Finset.singleton_subset_iff.mpr q.property
  have hn : sourceDiary ∉ A := by simpa [A, eq_comm] using hq
  let z := wireBasisEquiv (singletonWireEquiv q.val)
  let eW : Unselected ({q} : Finset (Selected B)) ≃ Extra A B :=
    { toFun := fun b => ⟨b.val.val, b.val.property, fun hb =>
        b.property (Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp hb)))⟩
      invFun := fun b => ⟨⟨b.val,b.property.1⟩, fun hb =>
        b.property.2 (Finset.mem_singleton.mpr (congrArg Subtype.val
          (Finset.mem_singleton.mp hb)))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := Equiv.prodCongr (Equiv.prodCongr (Equiv.refl DiaryBasis) z.symm)
    (wireBasisEquiv eW)
  have hc : (referenceTraceChart DiaryBasis (oneWireChart q)).trans e =
      referenceTraceChart DiaryBasis (nestedChart h) := by
    apply Equiv.ext
    intro x
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext p
        have hp : p.val = q.val := Finset.mem_singleton.mp p.property
        exact congrArg x.2 (Subtype.ext hp.symm)
    · funext p
      rfl
  let ρ := Translation.Status.source sourceSchedule t
  let ez := Equiv.prodCongr (Equiv.refl DiaryBasis) z.symm
  have hret : (physicalOutput q ρ).reindex ez = refCut t A := by
    classical
    rw [SourceIndependence.OneGateScope.physical_output_trace,
      ← density_marginal_reindex_prod _ ez (wireBasisEquiv eW),
      density_reindex_trans, hc]
    exact refCut_restrict t h
  obtain ⟨σ,hσ⟩ := refCut_omitting_diary t A hn
  refine ⟨σ.reindex z, ?_⟩
  have hre : physicalOutput q (unitReferenceSource t) =
      (physicalOutput q ρ).reindex (Equiv.prodCongr diaryBit (Equiv.refl _)) := by
    unfold physicalOutput unitReferenceSource
    rw [← reference_reindex_family, density_reindex_trans, density_reindex_trans]
    rfl
  rw [hre]
  have hc' : (Equiv.prodCongr (Equiv.refl DiaryBasis) z.symm).trans
      (Equiv.prodCongr diaryBit z) = Equiv.prodCongr diaryBit (Equiv.refl (Basis Unit)) := by
    apply Equiv.ext
    intro x
    exact Prod.ext rfl (z.apply_symm_apply x.2)
  rw [← hc', ← density_reindex_trans, hret, hσ, tensor_reindex_pair]
  congr 1
  apply density_ext
  ext i j
  simp [Density.reindex,maximallyMixed, Fintype.card_congr diaryBit, Function.comp_def]


private theorem mixed_reference_response {R I : Type} [Fintype R] [DecidableEq R]
    [Nonempty R] [Fintype I] [DecidableEq I] (σ : Density I) (P : CMatrix R R) :
    encodedOperator ((maximallyMixed R).tensor σ) P = Matrix.trace P • σ.matrix := by
  ext i j
  have hn : (Fintype.card R : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [encodedOperator, referenceBlock, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Density.tensor, Matrix.kronecker_apply, maximallyMixed, Matrix.diagonal_apply]
  simp only [ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.sum_mul]
  change _ = (∑ r : R, P r r) * σ.matrix i j
  field_simp

open SixBirdsNeedles.XiCore in
private theorem schur_of_zero_access {V W A : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (e : V ≃ₗ[ℝ] W) (L : W →L[ℝ] A) (hl : L = 0)
    (h : ∀ v w, inner ℝ (e v) (e w) = (1/4 : ℝ) * inner ℝ v w) :
    xi e.symm.toLinearMap.toContinuousLinearMap L = (4 : ℝ) • ContinuousLinearMap.id ℝ V := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  letI : CompleteSpace W := FiniteDimensional.complete ℝ W
  let T := e.symm.toLinearMap.toContinuousLinearMap
  have adj (v : V) : T.adjoint v = (4 : ℝ) • e v := by
    apply ext_inner_left ℝ
    intro w
    obtain ⟨x,rfl⟩ := e.surjective w
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_smul_right, h]
    change inner ℝ (e.symm (e x)) v = _
    rw [e.symm_apply_apply]
    ring
  subst L
  simp only [xi, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, sub_zero, gram]
  apply ContinuousLinearMap.ext
  intro v
  change T (T.adjoint v) = (4 : ℝ) • v
  rw [adj, map_smul]
  change (4 : ℝ) • e.symm (e v) = _
  rw [e.symm_apply_apply]

open Adequacy SixBirdsNeedles.XiCore in
theorem physical_xi_early (t : EvaporationClock 5) (ht : t.val < 3) :
    physicalXi sourceSchedule t ∅ = (4 : ℝ) • ContinuousLinearMap.id ℝ
      (HS.TracelessSpace DiaryBasis) := by
  obtain ⟨σ,hσ⟩ := early_reference_access_product t ht
  have ha : accessProbe sourceSchedule t ∅ = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (encodingEquiv sourceSchedule t).surjective x
    rw [accessProbe_encoded]
    apply Subtype.ext
    apply HS.toMatrix_injective
    change krausMap (accessEncodingChannel sourceSchedule t ∅).op (HS.toMatrix v.val) = 0
    rw [← accessEncodingChannel_response, ← Translation.Status.source, hσ,
      mixed_reference_response]
    have hz : Matrix.trace (HS.toMatrix v.val) = 0 := by
      apply Complex.ext
      · exact v.property
      · have hh := HS.toMatrix_hermitian v.val
        have hstar := congrArg Matrix.trace hh
        rw [Matrix.trace_conjTranspose] at hstar
        have hi := congrArg Complex.im hstar
        simp only [Complex.star_def, Complex.conj_im] at hi
        change (Matrix.trace (HS.toMatrix v.val)).im = 0
        linarith
    simp [hz]
  exact schur_of_zero_access (encodingEquiv sourceSchedule t) (accessProbe sourceSchedule t ∅)
    ha (by
      intro v w
      have hc : Fintype.card (Fin 2 → Bool) = 4 := by decide
      rw [P2OriginalCanonicalMetric.canonical_encodingEquiv_inner, hc]
      norm_num)


open Adequacy in
theorem physical_xi_profile (t : EvaporationClock 5) :
    physicalXi sourceSchedule t ∅ =
      if t.val < 3 then (4 : ℝ) • ContinuousLinearMap.id ℝ (HS.TracelessSpace DiaryBasis)
      else 0 := by
  split_ifs with h
  · exact physical_xi_early t h
  · exact physical_xi_late t (by omega)

private theorem local_channel_on_product {R I O K : Type} [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
    (M : KrausFamily I O K) (σ : Density R) (τ : Density I) :
    (M.withReference R).apply (σ.tensor τ) = σ.tensor (M.apply τ) := by
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  rw [M.withReference_entry]
  simp only [Density.tensor, Matrix.kronecker_apply, KrausFamily.apply, krausMap,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem product_bell_fidelity {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    (σ : Density R) :
    (Matrix.trace ((bellDensity R).matrix * ((maximallyMixed R).tensor σ).matrix)).re =
      ((Fintype.card R : ℝ)⁻¹)^2 := by
  have h (r a : R) :
      ((bellDensity R).matrix * ((maximallyMixed R).tensor σ).matrix) (r,a) (r,a) =
      if r = a then ((Fintype.card R : ℂ)⁻¹)^2 * σ.matrix r r else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [bell_density_entry, Density.tensor, Matrix.kronecker_apply, maximallyMixed,
      Matrix.diagonal_apply]
    by_cases hra : r = a
    · subst a
      simp only [true_and, ite_true, ite_mul, mul_ite, mul_zero, zero_mul,
        Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp [pow_two, mul_assoc]
    · simp [hra]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, h]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]
  change ((((Fintype.card R : ℂ)⁻¹)^2) * Matrix.trace σ.matrix).re = _
  rw [σ.trace_one, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_pow, Complex.ofReal_re]

open Translation.RecoveryTolerance in
theorem unrestricted_recovery_optimum (t : EvaporationClock 5) :
    AttainedOptimum (Translation.Status.source sourceSchedule t)
      (if t.val < 3 then 1/4 else 1) := by
  by_cases ht : t.val < 3
  · rw [if_pos ht]
    obtain ⟨σ,hσ⟩ := early_reference_access_product t ht
    have hf (K : Type) [Fintype K]
        (M : KrausFamily (Basis (Selected (clockAccess t))) DiaryBasis K) :
        quantumBellFidelity ((M.withReference DiaryBasis).apply
          (Translation.Status.source sourceSchedule t)) = 1/4 := by
      rw [hσ, local_channel_on_product, quantumBellFidelity, product_bell_fidelity]
      have hcard : Fintype.card DiaryBasis = 2 := by decide
      norm_num [hcard]
    refine ⟨fun K _ M => le_of_eq (hf K M), ?_⟩
    let W := Basis (Selected (clockAccess t))
    let out := zeroWord (Fin 1)
    let reset : KrausFamily W DiaryBasis W :=
      { op := fun w i j => if i = out ∧ w = j then 1 else 0
        complete := by
          ext i j
          simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
            ite_and, apply_ite star, mul_ite, eq_comm] }
    let q := Fintype.equivFin W
    let M : KrausFamily W DiaryBasis (Fin (Fintype.card W)) :=
      { op := fun k => reset.op (q.symm k)
        complete := (q.symm.sum_comp (fun k => (reset.op k)ᴴ * reset.op k)).trans reset.complete }
    exact ⟨_,M,hf _ M⟩
  · rw [if_neg ht]
    apply exact_certificate
    apply (Translation.Recovery.coherent_radiation_channel_boundary sourceSchedule t).1.mpr
    rw [coherent_collapse_eq_three]
    omega


open SourceIndependence.ZeroCodeScope in
theorem zero_depth_bell_overlap (t : EvaporationClock 5) (ht : 3 ≤ t.val) (cap : ℕ)
    (c : CoherentCircuit.Code (Selected (clockAccess t)) (Fin 1) cap 0) :
    let output := CoherentCircuit.run c (Translation.Status.source sourceSchedule t)
    let namedOutput := output.reindex (Equiv.prodCongr diaryBit diaryBit)
    (∃ q : Selected (clockAccess t),
      namedOutput = physicalOutput q (unitReferenceSource t) ∧
        quantumBellFidelity output = if q.val = sourceDiary then 0 else 1/4) ∨
    (namedOutput = (unitReferenceSource t).marginalRight.tensor
        (basisState (zeroWord Unit)) ∧ quantumBellFidelity output = 1/4) := by
  dsimp only
  let W := Selected (clockAccess t)
  let cUnit : QuantumCode W Unit cap 0 := ⟨c.val.1, c.val.2.trans diaryUnit⟩
  let ρ := Translation.Status.source sourceSchedule t
  let e := Equiv.prodCongr diaryBit diaryBit
  have hr : referenceRun cUnit (unitReferenceSource t) =
      (CoherentCircuit.run c ρ).reindex e := by
    change (realizedQuantum c.val.1.1.val c.val.1.2.1.val c.val.1.2.2.1
      (unitReferenceSource t)).reindex
      (Equiv.prodCongr (Equiv.refl (Basis Unit)) (wireBasisEquiv (c.val.2.trans diaryUnit))) =
      ((realizedQuantum c.val.1.1.val c.val.1.2.1.val c.val.1.2.2.1 ρ).reindex
        (Equiv.prodCongr (Equiv.refl DiaryBasis) (wireBasisEquiv c.val.2))).reindex e
    simp only [realized_quantum_return,unitReferenceSource,← reference_reindex_family,
      density_reindex_trans]
    rfl
  have hf : quantumBellFidelity (CoherentCircuit.run c ρ) =
      quantumBellFidelity (referenceRun cUnit (unitReferenceSource t)) := by
    rw [hr]
    have h := trace_relocate e ((bellDensity DiaryBasis).matrix * (CoherentCircuit.run c ρ).matrix)
    rw [relocate_mul] at h
    change Matrix.trace (((bellDensity DiaryBasis).reindex e).matrix *
      ((CoherentCircuit.run c ρ).reindex e).matrix) = _ at h
    rw [bellDensity_reindex] at h
    exact (congrArg Complex.re h).symm
  have hcard : Fintype.card (Basis Unit) = 2 := by decide
  rw [hf]
  rcases zero_code_reference_scope (R := Basis Unit) cUnit with ⟨q,hq⟩ | hfresh
  · left
    refine ⟨q,hr.symm.trans (hq _),?_⟩
    rw [hq]
    by_cases h : q.val = sourceDiary
    · have hqD : q = diaryWire t ht := Subtype.ext h
      rw [if_pos h, hqD, physical_output_diary t ht, unit_source_fidelity_zero]
    · obtain ⟨σ,hσ⟩ := physical_output_spectator t q h
      rw [if_neg h, hσ, quantumBellFidelity, product_bell_fidelity]
      norm_num [hcard]
  · right
    refine ⟨hr.symm.trans (hfresh _),?_⟩
    have href : (unitReferenceSource t).marginalRight = maximallyMixed (Basis Unit) := by
      have hh := congrArg (fun σ : Density _ => σ.marginalRight) (physical_output_diary t ht)
      dsimp only at hh
      rw [unit_source_reference] at hh
      rw [physicalOutput, density_marginal_reindex_prod, quantum_reference_marginal] at hh
      exact hh
    rw [hfresh, href, unit_fresh_output_fidelity]

open Translation.Status in
theorem exact_optional_depth (t : EvaporationClock 5) (cap : ℕ) :
    optionalDepth cap (source sourceSchedule t) = if t.val < 3 then none else some 1 := by
  split_ifs with ht
  · exact (before_collapse_exclusion sourceSchedule t cap
      (by rwa [coherent_collapse_eq_three])).2.1
  · have h : 3 ≤ t.val := by omega
    obtain ⟨c,hc,_,_,_⟩ := one_hadamard_decoder t h cap
    let hex : HasFiniteDecoder cap (source sourceSchedule t) := ⟨1,c,hc⟩
    have hu := minimumDepth_le_of_success cap (source sourceSchedule t) hex c hc
    have hn : minimumDepth cap (source sourceSchedule t) hex ≠ 0 := by
      intro hz
      have hw := minimumDepth_attained cap (source sourceSchedule t) hex
      rw [hz] at hw
      obtain ⟨code,hcode⟩ := hw
      have hf := zero_depth_bell_overlap t h cap code
      dsimp only at hf
      rw [(CoherentCircuit.exact_success_iff _ _).mp hcode, quantum_bell_fidelity_one] at hf
      rcases hf with ⟨q,_,hq⟩ | ⟨_,hf⟩
      · split_ifs at hq <;> norm_num at hq
      · norm_num at hf
    simp only [optionalDepth, dif_pos hex]
    congr 1
    omega

open Translation.Status in
theorem exact_depth_status (t : EvaporationClock 5) (ht : 3 ≤ t.val) (cap budget : ℕ) :
    (status cap budget (source sourceSchedule t) .overBudget ↔ budget = 0) ∧
      (status cap budget (source sourceSchedule t) .accessible ↔ 1 ≤ budget) := by
  have hd : optionalDepth cap (source sourceSchedule t) = some 1 := by
    rw [exact_optional_depth, if_neg (by omega)]
  have hs := status_cases cap budget (source sourceSchedule t)
  rw [hd] at hs
  simpa [Nat.lt_one_iff] using hs.2.2

open Translation.Status in
theorem source_resource_return : Exact.ResourceReturn sourceSchedule 1 := by
  intro t
  refine ⟨(Translation.Recovery.coherent_radiation_channel_boundary sourceSchedule t).1,
    ?_,?_⟩
  · rw [exact_optional_depth, coherent_collapse_eq_three]
    split_ifs <;> simp_all
  · rw [coherent_collapse_eq_three]
    intro ht
    have hd : optionalDepth 1 (source sourceSchedule t) = some 1 := by
      rw [exact_optional_depth, if_neg (by omega)]
    have hb : 1 ≤ compilationBound (order := sourceOrder) t ∅ := by
      unfold compilationBound
      rw [Fintype.card_fin]
      omega
    obtain ⟨code,hcode,hbill,hexclude⟩ :=
      optionalDepth_some_witness 1 (source sourceSchedule t) 1 hd
    refine ⟨1,hd,hb,code,hcode,hbill,hexclude,fun budget => ?_⟩
    simpa [Nat.lt_one_iff] using exact_depth_status t ht 1 budget


private theorem renyi_tensor_product {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (ρ : Density I) (σ : Density J) :
    renyiTwoBits (ρ.tensor σ) = renyiTwoBits ρ + renyiTwoBits σ := by
  have hp : purity (ρ.tensor σ) = purity ρ * purity σ := by
    change (Matrix.trace ((ρ.matrix ⊗ₖ σ.matrix) * (ρ.matrix ⊗ₖ σ.matrix))).re = _
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
    unfold purity
    have him : (Matrix.trace (ρ.matrix * ρ.matrix)).im = 0 := by
      have hh := congrArg Complex.im (Matrix.trace_conjTranspose (ρ.matrix * ρ.matrix))
      rw [Matrix.conjTranspose_mul, ρ.positive.isHermitian.eq] at hh
      simp only [Complex.star_def, Complex.conj_im] at hh
      linarith
    rw [Complex.mul_re, him, zero_mul, sub_zero]
  simp only [renyiTwoBits_eq_purity]
  change -Real.log (purity (ρ.tensor σ)) / Real.log 2 = _
  rw [hp, Real.log_mul (ne_of_gt (purity_pos ρ)) (ne_of_gt (purity_pos σ))]
  change -(_ + _) / _ = -Real.log (purity ρ) / _ + -Real.log (purity σ) / _
  rw [neg_add, add_div]

private theorem comm_tensor_marginal {I J : Type} [Fintype I] [Fintype J]
    (ρ : Density I) (σ : Density J) :
    ((ρ.tensor σ).reindex (Equiv.prodComm I J)).marginalRight = σ := by
  apply density_ext
  ext i j
  change (∑ k : I, ρ.matrix k k * σ.matrix i j) = _
  rw [← Finset.sum_mul]
  change Matrix.trace ρ.matrix * σ.matrix i j = _
  rw [ρ.trace_one, one_mul]

private theorem reference_complement_marginal {R A C : Type} [Fintype R] [DecidableEq R]
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] (ρ : Density (R × (A × C))) :
    (complementJoint ρ).marginalRight = (referenceAccess ρ).marginalRight := by
  apply density_ext
  ext i j
  change (∑ c : C, ∑ a : A, ρ.matrix (i,(a,c)) (j,(a,c))) = _
  change _ = (∑ a : A, ∑ c : C, ρ.matrix (i,(a,c)) (j,(a,c)))
  exact Finset.sum_comm

private def mutualInformationTwo {R C : Type} [Fintype R] [DecidableEq R]
    [Fintype C] [DecidableEq C] (ρ : Density (R × C)) : ℝ :=
  renyiTwoBits ρ.marginalRight +
    renyiTwoBits (ρ.reindex (Equiv.prodComm _ _)).marginalRight - renyiTwoBits ρ

private theorem early_complement_information {R A C : Type}
    [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (ρ : Density (R × (A × C))) (hp : HasPureKet ρ) (σ : Density A)
    (hσ : referenceAccess ρ = (maximallyMixed R).tensor σ) :
    mutualInformationTwo (complementJoint ρ) =
      2 * renyiTwoBits (maximallyMixed R) := by
  have hRef : (complementJoint ρ).marginalRight = maximallyMixed R := by
    rw [reference_complement_marginal, hσ, density_tensor_marginal]
  have hm : accessMarginal ρ = σ := by
    calc
      accessMarginal ρ = ((referenceAccess ρ).reindex (Equiv.prodComm R A)).marginalRight := by
        apply density_ext
        ext i j
        change (∑ x : R × C, ρ.matrix (x.1,(i,x.2)) (x.1,(j,x.2))) = _
        rw [Fintype.sum_prod_type]
        rfl
      _ = σ := by rw [hσ, comm_tensor_marginal]
  have h₁ := (hp.reindex accessFirst).marginal_entropy
  have h₂ := (hp.reindex (Equiv.prodAssoc R A C).symm).marginal_entropy
  change renyiTwoBits (accessMarginal ρ) = renyiTwoBits (complementJoint ρ) at h₁
  have hc : (((ρ.reindex (Equiv.prodAssoc R A C).symm).reindex
      (Equiv.prodComm (R × A) C)).marginalRight) =
      ((complementJoint ρ).reindex (Equiv.prodComm _ _)).marginalRight := by
    apply density_ext
    ext a b
    change (∑ x : R × A, ρ.matrix (x.1,(x.2,a)) (x.1,(x.2,b))) = _
    rw [Fintype.sum_prod_type]
    rfl
  rw [hc] at h₂
  change renyiTwoBits (referenceAccess ρ) =
    renyiTwoBits ((complementJoint ρ).reindex (Equiv.prodComm _ _)).marginalRight at h₂
  rw [hm] at h₁
  rw [hσ, renyi_tensor_product] at h₂
  unfold mutualInformationTwo
  rw [hRef, ← h₂, ← h₁]
  ring

private theorem product_information_zero {R C : Type} [Fintype R] [DecidableEq R]
    [Fintype C] [DecidableEq C] (r : Density R) (s : Density C) :
    mutualInformationTwo (r.tensor s) = 0 := by
  rw [mutualInformationTwo, density_tensor_marginal, comm_tensor_marginal, renyi_tensor_product]
  ring

/-- Rényi-2 mutual information with the actual retained hole and formation purifier. -/
def refHoleFormationInformation (t : EvaporationClock 5) : ℝ :=
  mutualInformationTwo (complementJoint (coherentScheduleState sourceSchedule t ∅))

theorem ref_hole_formation_information (t : EvaporationClock 5) :
    refHoleFormationInformation t = if t.val < 3 then 2 else 0 := by
  by_cases ht : t.val < 3
  · rw [if_pos ht, refHoleFormationInformation]
    obtain ⟨σ,hσ⟩ := early_reference_access_product t ht
    rw [early_complement_information _ (coherentScheduleState_pure sourceSchedule t ∅) σ hσ,
      maximallyMixed_qubits_entropy, Fintype.card_fin]
    norm_num
  · rw [if_neg ht, refHoleFormationInformation]
    obtain ⟨σ,hσ⟩ := late_reference_complement_decoupled t (by omega)
    rw [hσ, product_information_zero]


theorem traceless_diary_dimension : Module.finrank ℝ (HS.TracelessSpace DiaryBasis) = 3 := by
  rw [HS.finrank_tracelessSpace]
  decide


open SixBirdsBH.Decoding.NativeClassicalOutput in
theorem uniform_classical_hadamard_z (t : EvaporationClock 5) (ht : 3 ≤ t.val) :
    let c := (diaryDecoder t ht 0).val
    letI : Fintype (MultiHistory c.1.2.1.val) := programHistoryFintype _
    letI : Fintype (Unselected c.1.2.2.1) := inferInstance
    letI : Fintype (Basis (Unselected c.1.2.2.1)) := inferInstance
    ∀ (d : Fin 1 → Bool) (f : Fin 2 → Bool),
      computationalLaw ((quantumCodeFamily c).apply
        (classicalAccessDensity sourceSchedule t ∅ d f)) = FiniteLaw.point d := by
  dsimp only
  let c := (diaryDecoder t ht 0).val
  letI : Fintype (MultiHistory c.1.2.1.val) := programHistoryFintype _
  letI : Fintype (Unselected c.1.2.2.1) := inferInstance
  letI : Fintype (Basis (Unselected c.1.2.2.1)) := inferInstance
  let M := quantumCodeFamily c
  have hex := diary_decoder_exact t ht 0
  have hM := coherent_recovery_uniform_formation sourceSchedule t ∅ M
    ((quantumCodeFamily_run c (Translation.Status.source sourceSchedule t)).trans hex)
  intro d f
  have hd : M.apply (classicalAccessDensity sourceSchedule t ∅ d f) =
      basisState (flagWord d) :=
    density_ext (coherent_decoder_classical_return sourceSchedule t ∅ M hM d f)
  change computationalLaw (M.apply _) = _
  rw [hd, computationalLaw_basis]

private theorem rotated_diary_diagonal (t : EvaporationClock 5) (ht : 0 < t.val)
    (d : Bool) (b : DiaryBasis × PUnit) :
    (diaryEvolution (noReference (diaryInput d)) t).matrix b b = (1/2 : ℂ) := by
  unfold diaryEvolution noReference diaryInput
  rw [basisState_reindex, SixBirdsBH.Examples.basis_encoded_matrix]
  change ((diaryOperator t b.1 (flagWord (diaryFlags d))) *
    (1 : CMatrix PUnit PUnit) b.2 PUnit.unit) * star
      ((diaryOperator t b.1 (flagWord (diaryFlags d))) *
        (1 : CMatrix PUnit PUnit) b.2 PUnit.unit) = _
  rcases b with ⟨b,⟨⟩⟩
  rw [Matrix.one_apply_eq, mul_one, diary_single_gate_entry t ht]
  have h : hadamardCoefficient * star hadamardCoefficient = (1/2 : ℂ) :=
    (mul_comm _ _).trans hadamardCoefficient_norm
  change OneGate.h.matrix (b 0) (flagWord (diaryFlags d) 0) *
    star (OneGate.h.matrix (b 0) (flagWord (diaryFlags d) 0)) = _
  generalize b 0 = v
  cases d <;> fin_cases v <;> norm_num [OneGate.matrix, SingleClifford.matrix,
    diaryFlags, flagWord, h] <;> exact h

private theorem full_classical_diagonal_independent (t : EvaporationClock 5) (ht : 0 < t.val)
    (d d' : Bool) (f : FormationFlag) (b : Basis Physical × Basis (Fin 0)) :
    (sourceSchedule.state (classicalSource (d,f)) t.val).matrix b b =
      (sourceSchedule.state (classicalSource (d',f)) t.val).matrix b b := by
  let e := (placedBasis (Fin 0)).trans (spectatorChart classicalEnvironment)
  have he (d : Bool) : (sourceSchedule.state (classicalSource (d,f)) t.val).reindex e =
      (spectatorEvolution (noReference (formationInput f)) t).tensor
        (diaryEvolution (noReference (diaryInput d)) t) := by
    rw [show e = (placedBasis (Fin 0)).trans (spectatorChart classicalEnvironment) from rfl,
      ← density_reindex_trans, source_state_transport, classicalSource, ← classical_input_placement]
    exact classical_state_blocks d f t
  have hh (d : Bool) := congrArg (fun σ : Density _ => σ.matrix (e b) (e b)) (he d)
  simp only [Density.reindex, Matrix.submatrix_apply, Equiv.symm_apply_apply] at hh
  rw [hh d, hh d']
  change (spectatorEvolution (noReference (formationInput f)) t).matrix (e b).1 (e b).1 *
      (diaryEvolution (noReference (diaryInput d)) t).matrix (e b).2 (e b).2 =
    (spectatorEvolution (noReference (formationInput f)) t).matrix (e b).1 (e b).1 *
      (diaryEvolution (noReference (diaryInput d')) t).matrix (e b).2 (e b).2
  rw [rotated_diary_diagonal t ht, rotated_diary_diagonal t ht]

open SixBirdsBH.Decoding.NativeClassicalOutput in
theorem raw_z_diary_independent (t : EvaporationClock 5) (f : FormationFlag) (d d' : Bool) :
    diagonalLaw (classicalAccessDensity sourceSchedule t ∅ (diaryFlags d) (formationFlags f)) =
      diagonalLaw (classicalAccessDensity sourceSchedule t ∅ (diaryFlags d') (formationFlags f)) := by
  by_cases ht : t.val < 3
  · rw [(original_equal_iff_collisionSpace sourceSchedule t ∅ _ _ _ _).mpr
      (early_collisions t ht _)]
  · apply FiniteLaw.ext
    intro a
    change (∑ e : Basis (Unselected (clockAccess t)) × Basis (Fin 0),
      (sourceSchedule.state (classicalSource (d,f)) t.val).matrix
        ((accessChart (clockAccess t)).symm (a,e))
        ((accessChart (clockAccess t)).symm (a,e))).re = _
    change _ = (∑ e : Basis (Unselected (clockAccess t)) × Basis (Fin 0),
      (sourceSchedule.state (classicalSource (d',f)) t.val).matrix
        ((accessChart (clockAccess t)).symm (a,e))
        ((accessChart (clockAccess t)).symm (a,e))).re
    simp only [full_classical_diagonal_independent t (by omega : 0 < t.val) d d' f]


end PhysicalProduct

open scoped ComplexOrder in
open P2OriginalCompletedRecovery P2OriginalSupportedPetz in
private theorem conditioned_access_support (t : EvaporationClock 5)
    (f : Fin 2 → Bool) (X : CMatrix DiaryBasis DiaryBasis) :
    (1 - originalSupport sourceSchedule t ∅) *
      krausMap (conditionedAccessChannel sourceSchedule t ∅ f).op X = 0 := by
  let E := accessEncodingChannel sourceSchedule t ∅
  let Q := 1 - originalSupport sourceSchedule t ∅
  let K := (Fin 2 → Bool) ×
    ((Unit × Unit) × Basis (Unselected (clockAccess t)))
  have hQ : Qᴴ = Q := by
    dsimp only [Q]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, originalSupport_adjoint]
  have hQQ : Q*Q = Q := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      originalSupport_square, sub_self, sub_zero, Matrix.one_mul]
  have hov : Q * krausMap E.op (maximallyMixed DiaryBasis).matrix = 0 := by
    change (1 - originalSupport sourceSchedule t ∅) *
      krausMap (accessEncodingChannel sourceSchedule t ∅).op (maximallyMixed DiaryBasis).matrix = 0
    rw [originalOutput_is_channel_reference, originalOutput_eq, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.one_mul, originalSupport_square, sub_self, smul_zero]
  have hα : (Fintype.card DiaryBasis : ℂ)⁻¹ ≠ 0 := by
    have hc : Fintype.card DiaryBasis = 2 := by decide
    rw [hc]
    norm_num
  have hsum : ∑ k : K, Q * (E.op k * (E.op k)ᴴ) = 0 := by
    have hId : (maximallyMixed DiaryBasis).matrix =
        (Fintype.card DiaryBasis : ℂ)⁻¹ • (1 : CMatrix DiaryBasis DiaryBasis) := by
      ext i j
      simp [maximallyMixed, Matrix.diagonal_apply, Matrix.one_apply, mul_ite]
    rw [hId, krausMap_smul, Matrix.mul_smul, smul_eq_zero] at hov
    have hh := hov.resolve_left hα
    simpa [krausMap, Matrix.mul_sum] using hh
  have trace_eq (k : K) :
      Matrix.trace (Q * (E.op k * (E.op k)ᴴ)) =
        Matrix.trace ((Q*E.op k)ᴴ * (Q*E.op k)) := by
    rw [Matrix.conjTranspose_mul, hQ, Matrix.mul_assoc, ← Matrix.mul_assoc Q Q, hQQ,
      ← Matrix.trace_mul_comm (Q*E.op k) (E.op k)ᴴ, Matrix.mul_assoc]
  have ht : ∑ k : K, (Matrix.trace ((Q*E.op k)ᴴ * (Q*E.op k))).re = 0 := by
    simp_rw [← trace_eq]
    rw [← Complex.re_sum, ← Matrix.trace_sum, hsum, Matrix.trace_zero, Complex.zero_re]
  have hpos (k : K) : 0 ≤ (Matrix.trace ((Q*E.op k)ᴴ * (Q*E.op k))).re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ =>
      (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self (Q*E.op k)).diag_nonneg).1
  have hz (k : K) : Q * E.op k = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    apply Complex.ext
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hpos i).mp ht k (Finset.mem_univ _)
    · have h := congrArg Complex.im (Matrix.trace_conjTranspose ((Q*E.op k)ᴴ * (Q*E.op k)))
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
      simp only [Complex.star_def, Complex.conj_im, Complex.zero_im] at h ⊢
      linarith
  have hne : bellCoefficient (Fin 2 → Bool) ≠ 0 := by
    intro he
    have h := bellCoefficient_sq (Fin 2 → Bool)
    rw [he, zero_mul] at h
    have hc : Fintype.card (Fin 2 → Bool) = 4 := by decide
    norm_num [hc] at h
  have hoff (k : (Unit × Unit) × Basis (Unselected (clockAccess t))) :
      Q * (conditionedAccessChannel sourceSchedule t ∅ f).op k = 0 := by
    have h := hz (f,k)
    change Q * (bellCoefficient (Fin 2 → Bool) •
      (conditionedAccessChannel sourceSchedule t ∅ f).op k) = 0 at h
    rw [Matrix.mul_smul, smul_eq_zero] at h
    exact h.resolve_left hne
  change Q * krausMap (conditionedAccessChannel sourceSchedule t ∅ f).op X = _
  unfold krausMap
  rw [Matrix.mul_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hoff, Matrix.zero_mul, Matrix.zero_mul]

open P2OriginalCompletedRecovery P2OriginalSupportedPetz in
theorem supported_petz_returns_operator (t : EvaporationClock 5) (ht : 3 ≤ t.val)
    (f : Fin 2 → Bool) (X : CMatrix DiaryBasis DiaryBasis) :
    ordinaryPetz sourceSchedule t ∅
      (krausMap (conditionedAccessChannel sourceSchedule t ∅ f).op X) = X := by
  have h := P2OriginalUniformComplexReferenceProposal.original_completed_conditioned_left_inverse_of_Xi_zero
    sourceSchedule t ∅ (physical_xi_late t ht) f X
  rw [actual_completed_is_uniform_Petz, conditioned_access_support, Matrix.trace_zero,
    zero_smul, add_zero] at h
  exact h

open P2OriginalSupportedPetz in
theorem supported_petz_matrix_unit (t : EvaporationClock 5) (ht : 3 ≤ t.val)
    (f : Fin 2 → Bool) (i j : DiaryBasis) :
    ordinaryPetz sourceSchedule t ∅
      (krausMap (conditionedAccessChannel sourceSchedule t ∅ f).op (Matrix.single i j 1)) =
        Matrix.single i j 1 :=
  supported_petz_returns_operator t ht f _


/-- The placed full-input operator calculation includes the off-diagonal diary
    entries and uses the actual formation-purification trace at every clock. -/
theorem placed_operator_hilbert_schmidt (t : EvaporationClock 5)
    (X : CMatrix (DiaryBasis × PUnit) (DiaryBasis × PUnit)) :
    let U := allSixSchedule.cumulative t.val ⊗ₖ (1 : CMatrix (Basis (Fin 2)) _)
    let Y := partialTraceRight (relocate (traceFormationChart classicalPurifiedEnvironment)
      (U * placedDiaryOperator classicalPurifiedEnvironment (bellDensity PairBasis) X * Uᴴ))
    Matrix.trace (Yᴴ * Y) = (1/4 : ℂ) * Matrix.trace (Xᴴ * X) := by
  dsimp only
  rw [formation_trace_from_placed_operator]
  let V := spectatorOperator t
  let L : CMatrix (DiaryBasis × PUnit) (DiaryBasis × PUnit) :=
    diaryOperator t ⊗ₖ (1 : CMatrix PUnit PUnit)
  let seed := (((blankInput.tensor (bellDensity PairBasis)).reindex
      (Equiv.prodAssoc PairBasis PairBasis PairBasis).symm))
  let σ := (spectatorEvolution (bellDensity PairBasis) t).marginalRight
  have hσ : σ.matrix = V * (blankInput.tensor (maximallyMixed PairBasis)).matrix * Vᴴ := by
    change partialTraceRight ((V ⊗ₖ (1 : CMatrix PairBasis _)) * seed.matrix *
      (V ⊗ₖ (1 : CMatrix PairBasis _))ᴴ) = _
    rw [partialTraceRight_local_isometry _ _ (by
      change (1 : CMatrix PairBasis _)ᴴ * 1 = 1
      rw [Matrix.conjTranspose_one, Matrix.one_mul])]
    have hs : seed.marginalRight = blankInput.tensor (maximallyMixed PairBasis) := by
      apply density_ext
      ext i j
      change (∑ k : PairBasis, blankInput.matrix i.1 j.1 *
        (bellDensity PairBasis).matrix (i.2,k) (j.2,k)) = _
      rw [← Finset.mul_sum]
      change blankInput.matrix i.1 j.1 *
        (bellDensity PairBasis).marginalRight.matrix i.2 j.2 = _
      rw [bellDensity_marginal]
      rfl
    change V * seed.marginalRight.matrix * Vᴴ = _
    rw [hs]
  have hV : IsEncoding V := relocate_isometry _ _ (cliffordCircuit_isClifford (spectatorPrefix t)).1
  have hL : IsEncoding L :=
    local_product_isometry _ _ (diaryOperator_isometry t) (by
      change (1 : CMatrix PUnit _)ᴴ * 1 = 1
      rw [Matrix.conjTranspose_one, Matrix.one_mul])
  have hs : Matrix.trace (σ.matrixᴴ * σ.matrix) = (1/4 : ℂ) := by
    rw [hσ, encoding_hs_trace _ _ _ hV]
    let μ := maximallyMixed PairBasis
    have hcard : Fintype.card PairBasis = 4 := by decide
    have hp : Matrix.trace (μ.matrix * μ.matrix) = (1/4 : ℂ) := by
      change Matrix.trace ((Matrix.diagonal (fun _ : PairBasis => (Fintype.card PairBasis : ℂ)⁻¹)) *
        Matrix.diagonal (fun _ : PairBasis => (Fintype.card PairBasis : ℂ)⁻¹)) = _
      rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      norm_num [hcard]
    have hb : blankInput.matrix * blankInput.matrix = blankInput.matrix :=
      (basisState_hasPureKet (zeroWord (Fin 2))).idempotent
    change Matrix.trace ((blankInput.matrix ⊗ₖ μ.matrix)ᴴ * (blankInput.matrix ⊗ₖ μ.matrix)) = _
    rw [Matrix.conjTranspose_kronecker, blankInput.positive.isHermitian.eq,
      μ.positive.isHermitian.eq, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      hb, blankInput.trace_one, hp, one_mul]
  change Matrix.trace ((σ.matrix ⊗ₖ (L * X * Lᴴ))ᴴ * (σ.matrix ⊗ₖ (L * X * Lᴴ))) = _
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    hs, encoding_hs_trace _ _ _ hL]


end SixBirdsBH.AllSixFinite
