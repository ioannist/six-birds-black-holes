/- Original B.2 optimized recovery packet. Canonical adoption preserves the reviewed working Source body; Root owns execution and acceptance. -/
import SixBirdsBH.Recovery.InputKernel.Witnesses
import Mathlib.Data.Finset.Max

/-! Exact blank-coset optimization on the original legal schedule.

Source construction only. No compiler or model execution is asserted here.
Radiation is free. Only original blank-Z corrections are varied; formation
coordinates are never supplied as stabilizer corrections. All diary logicals
share ONE optimized interior union. No ensemble distribution or efficiency
bound is asserted by this finite optimization return.
-/
noncomputable section
namespace SixBirdsBH.Recovery.CosetOptimization
open SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Recovery.InputKernel SixBirdsBH.Recovery.InputKernel.Witnesses
open SixBirdsBH.Decoding.PartialCut
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- Interior output support of one actual transported blank-corrected axis. -/
def axisInteriorSupport (S : LegalSchedule order) (c : EvaporationClock n)
    (b : Bool) (d : D) (eta : Z → ZMod 2) : Finset (ClassicalWires D F Z) :=
  (interiorSet (order:=order) c).filter fun w =>
    (wordBinary (S.compiled c.val) (diaryAxis b d + blankCorrection eta)).1 w ≠ 0 ∨
    (wordBinary (S.compiled c.val) (diaryAxis b d + blankCorrection eta)).2 w ≠ 0

/-- Axis-wise feasibility needs only one correction at a time. -/
def ClassicalFeasible (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : Prop :=
  ∀ d : D, ∃ eta : Z → ZMod 2, axisInteriorSupport S c true d eta ⊆ J

def CoherentFeasible (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : Prop :=
  ∀ b : Bool, ∀ d : D, ∃ eta : Z → ZMod 2, axisInteriorSupport S c b d eta ⊆ J

/-- Every classical diary Z representative uses the same acquired subset. -/
def classicalUnion (S : LegalSchedule order) (c : EvaporationClock n)
    (eta : D → Z → ZMod 2) : Finset (ClassicalWires D F Z) :=
  Finset.univ.biUnion fun d : D => axisInteriorSupport S c true d (eta d)

/-- Both logical axes of every diary qubit use the same acquired subset. -/
def coherentUnion (S : LegalSchedule order) (c : EvaporationClock n)
    (eta : Bool → D → Z → ZMod 2) : Finset (ClassicalWires D F Z) :=
  Finset.univ.biUnion fun a : Bool × D => axisInteriorSupport S c a.1 a.2 (eta a.1 a.2)

theorem axis_check_iff_support_subset (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (b : Bool) (d : D) (eta : Z → ZMod 2) :
    axisSupportCheck (S.compiled c.val) (accessSet (order:=order) c J) b d eta = true ↔
      axisInteriorSupport S c b d eta ⊆ J := by
  classical
  constructor
  · intro hc w hw
    have hz := of_decide_eq_true hc
    obtain ⟨hi,hnz⟩ := Finset.mem_filter.mp hw
    have hge : c.val ≤ (order w).val := (Finset.mem_filter.mp hi).2
    by_contra hJ
    have hnot : w ∉ accessSet (order:=order) c J := by
      simp only [accessSet,Finset.mem_union,not_or]
      refine ⟨?_,hJ⟩
      simp only [radiationSet,Finset.mem_filter,Finset.mem_univ,true_and]
      omega
    obtain ⟨hx,hz'⟩ := hz w hnot
    exact hnz.elim (fun h => h hx) (fun h => h hz')
  · intro hs
    apply decide_eq_true
    intro w hw
    have hout : ¬ (order w).val < c.val := by
      intro hlt
      exact hw (Finset.mem_union.mpr (Or.inl (by simp [radiationSet,hlt])))
    have hi : w ∈ interiorSet (order:=order) c := by
      simp only [interiorSet,Finset.mem_filter,Finset.mem_univ,true_and]
      omega
    have hzero : ¬ ((wordBinary (S.compiled c.val)
        (diaryAxis b d + blankCorrection eta)).1 w ≠ 0 ∨
        (wordBinary (S.compiled c.val) (diaryAxis b d + blankCorrection eta)).2 w ≠ 0) := by
      intro hnz
      have hm : w ∈ axisInteriorSupport S c b d eta := Finset.mem_filter.mpr ⟨hi,hnz⟩
      exact hw (Finset.mem_union.mpr (Or.inr (hs hm)))
    simpa only [not_or,not_not] using hzero

theorem classical_success_iff_feasible (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : ClassicalSuccess S c J ↔ ClassicalFeasible S c J := by
  constructor
  · intro hs d
    obtain ⟨eta,he⟩ := (noBadC_iff_witnesses _ _).mp
      ((noBadC_iff_classical_success S c J).mpr hs) d
    exact ⟨eta,(axis_check_iff_support_subset S c J true d eta).mp he⟩
  · intro hs
    apply noBadC_classical_success S c J
    apply (noBadC_iff_witnesses _ _).mpr
    intro d
    obtain ⟨eta,he⟩ := hs d
    exact ⟨eta,(axis_check_iff_support_subset S c J true d eta).mpr he⟩

theorem coherent_success_iff_feasible (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : CoherentSuccess S c J ↔ CoherentFeasible S c J := by
  constructor
  · intro hs b d
    obtain ⟨eta,he⟩ := (noBadQ_iff_witnesses _ _).mp
      ((noBadQ_iff_coherent_success S c J).mpr hs) b d
    exact ⟨eta,(axis_check_iff_support_subset S c J b d eta).mp he⟩
  · intro hs
    apply noBadQ_coherent_success S c J
    apply (noBadQ_iff_witnesses _ _).mpr
    intro b d
    obtain ⟨eta,he⟩ := hs b d
    exact ⟨eta,(axis_check_iff_support_subset S c J b d eta).mpr he⟩

theorem classical_union_subset_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (eta : D → Z → ZMod 2) (J : Finset (ClassicalWires D F Z)) :
    classicalUnion S c eta ⊆ J ↔ ∀ d, axisInteriorSupport S c true d (eta d) ⊆ J := by
  classical
  constructor
  · intro h d w hw
    exact h (Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ d,hw⟩)
  · intro h w hw
    obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp hw
    exact h d hd

theorem coherent_union_subset_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (eta : Bool → D → Z → ZMod 2) (J : Finset (ClassicalWires D F Z)) :
    coherentUnion S c eta ⊆ J ↔ ∀ b d, axisInteriorSupport S c b d (eta b d) ⊆ J := by
  classical
  constructor
  · intro h b d w hw
    exact h (Finset.mem_biUnion.mpr ⟨(b,d),Finset.mem_univ (b,d),hw⟩)
  · intro h w hw
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hw
    exact h a.1 a.2 ha

theorem classical_union_legal (S : LegalSchedule order) (c : EvaporationClock n)
    (eta : D → Z → ZMod 2) : LegalInterior (order:=order) c (classicalUnion S c eta) := by
  apply (legal_interior_iff c _).mpr
  apply (classical_union_subset_iff S c eta _).mpr
  intro d
  exact Finset.filter_subset _ _

theorem coherent_union_legal (S : LegalSchedule order) (c : EvaporationClock n)
    (eta : Bool → D → Z → ZMod 2) : LegalInterior (order:=order) c (coherentUnion S c eta) := by
  apply (legal_interior_iff c _).mpr
  apply (coherent_union_subset_iff S c eta _).mpr
  intro b d
  exact Finset.filter_subset _ _

theorem classical_union_success (S : LegalSchedule order) (c : EvaporationClock n)
    (eta : D → Z → ZMod 2) : ClassicalSuccess S c (classicalUnion S c eta) := by
  apply (classical_success_iff_feasible S c _).mpr
  intro d
  exact ⟨eta d,(classical_union_subset_iff S c eta _).mp Finset.Subset.rfl d⟩

theorem coherent_union_success (S : LegalSchedule order) (c : EvaporationClock n)
    (eta : Bool → D → Z → ZMod 2) : CoherentSuccess S c (coherentUnion S c eta) := by
  apply (coherent_success_iff_feasible S c _).mpr
  intro b d
  exact ⟨eta b d,(coherent_union_subset_iff S c eta _).mp Finset.Subset.rfl b d⟩

/-- Choice assembles axis-wise witnesses only AFTER source success was earned. -/
theorem classical_success_has_union_subset (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) :
    ∃ eta : D → Z → ZMod 2, classicalUnion S c eta ⊆ J := by
  classical
  have hf := (classical_success_iff_feasible S c J).mp hs
  choose eta he using hf
  exact ⟨eta,(classical_union_subset_iff S c eta J).mpr he⟩

theorem coherent_success_has_union_subset (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) :
    ∃ eta : Bool → D → Z → ZMod 2, coherentUnion S c eta ⊆ J := by
  classical
  have hf := (coherent_success_iff_feasible S c J).mp hs
  choose eta he using hf
  exact ⟨eta,(coherent_union_subset_iff S c eta J).mpr he⟩

/-- Minimum of an explicit finite image of actual corrected-support sizes. -/
def classicalMinimum (S : LegalSchedule order) (c : EvaporationClock n) : ℕ :=
  (Finset.univ.image fun eta : D → Z → ZMod 2 => (classicalUnion S c eta).card).min'
    (by classical exact Finset.image_nonempty.mpr Finset.univ_nonempty)

def coherentMinimum (S : LegalSchedule order) (c : EvaporationClock n) : ℕ :=
  (Finset.univ.image fun eta : Bool → D → Z → ZMod 2 => (coherentUnion S c eta).card).min'
    (by classical exact Finset.image_nonempty.mpr Finset.univ_nonempty)

theorem classical_minimum_attained (S : LegalSchedule order) (c : EvaporationClock n) :
    ∃ eta : D → Z → ZMod 2, (classicalUnion S c eta).card = classicalMinimum S c := by
  classical
  have hm : classicalMinimum S c ∈
      Finset.univ.image (fun eta : D → Z → ZMod 2 => (classicalUnion S c eta).card) := by
    unfold classicalMinimum
    exact Finset.min'_mem _ _
  obtain ⟨eta,_,he⟩ := Finset.mem_image.mp hm
  exact ⟨eta,he⟩

theorem coherent_minimum_attained (S : LegalSchedule order) (c : EvaporationClock n) :
    ∃ eta : Bool → D → Z → ZMod 2, (coherentUnion S c eta).card = coherentMinimum S c := by
  classical
  have hm : coherentMinimum S c ∈
      Finset.univ.image (fun eta : Bool → D → Z → ZMod 2 => (coherentUnion S c eta).card) := by
    unfold coherentMinimum
    exact Finset.min'_mem _ _
  obtain ⟨eta,_,he⟩ := Finset.mem_image.mp hm
  exact ⟨eta,he⟩

theorem classical_minimum_le (S : LegalSchedule order) (c : EvaporationClock n)
    (eta : D → Z → ZMod 2) : classicalMinimum S c ≤ (classicalUnion S c eta).card := by
  classical
  unfold classicalMinimum
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨eta,Finset.mem_univ eta,rfl⟩)

theorem coherent_minimum_le (S : LegalSchedule order) (c : EvaporationClock n)
    (eta : Bool → D → Z → ZMod 2) : coherentMinimum S c ≤ (coherentUnion S c eta).card := by
  classical
  unfold coherentMinimum
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨eta,Finset.mem_univ eta,rfl⟩)

/-- Exact original classical budget, optimizing the shared union of ALL Z axes. -/
theorem original_classical_budgets (S : LegalSchedule order) (c : EvaporationClock n) :
    descriptiveBudget S c = classicalMinimum S c ∧ operationalBudget S c = classicalMinimum S c := by
  have he : descriptiveBudget S c = classicalMinimum S c := by
    apply Nat.le_antisymm
    · obtain ⟨eta,he⟩ := classical_minimum_attained S c
      rw [← he]
      exact descriptiveBudget_le S c
        ⟨_,classical_union_legal S c eta,rfl,classical_union_success S c eta⟩
    · obtain ⟨J,_,hcard,hs⟩ := descriptiveBudget_spec S c
      obtain ⟨eta,hsub⟩ := classical_success_has_union_subset S c J hs
      exact (classical_minimum_le S c eta).trans ((Finset.card_le_card hsub).trans_eq hcard)
  exact ⟨he,(classical_budgets_equal S c).symm.trans he⟩

/-- Exact original coherent budget, optimizing ALL X and Z axes jointly. -/
theorem original_coherent_budget (S : LegalSchedule order) (c : EvaporationClock n) :
    coherentBudget S c = coherentMinimum S c := by
  apply Nat.le_antisymm
  · obtain ⟨eta,he⟩ := coherent_minimum_attained S c
    rw [← he]
    exact coherentBudget_le S c
      ⟨_,coherent_union_legal S c eta,rfl,coherent_union_success S c eta⟩
  · obtain ⟨J,_,hcard,hs⟩ := coherentBudget_spec S c
    obtain ⟨eta,hsub⟩ := coherent_success_has_union_subset S c J hs
    exact (coherent_minimum_le S c eta).trans ((Finset.card_le_card hsub).trans_eq hcard)

theorem classical_smaller_subsets_excluded (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hsmall : J.card < classicalMinimum S c) :
    ¬ ClassicalSuccess S c J := by
  intro hs
  obtain ⟨eta,hsub⟩ := classical_success_has_union_subset S c J hs
  exact Nat.not_lt_of_ge ((classical_minimum_le S c eta).trans (Finset.card_le_card hsub)) hsmall

theorem coherent_smaller_subsets_excluded (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hsmall : J.card < coherentMinimum S c) :
    ¬ CoherentSuccess S c J := by
  intro hs
  obtain ⟨eta,hsub⟩ := coherent_success_has_union_subset S c J hs
  exact Nat.not_lt_of_ge ((coherent_minimum_le S c eta).trans (Finset.card_le_card hsub)) hsmall

end SixBirdsBH.Recovery.CosetOptimization
