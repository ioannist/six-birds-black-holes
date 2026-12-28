import SixBirdsBH.Interior.Tolerance.Radius

namespace SixBirdsBH.Interior.Tolerance
variable {X Q R : Type}

/-- Lower/upper certificate tied to the original source and loss data. -/
structure OptimalFactor (P : FiniteCenterPackage X Q R) (d : NonnegativeLoss R R) where
  factor : AdmissibleFactor P
  radius : Rat
  nonnegative : 0 ≤ radius
  attains : FactorError P d factor.value = radius
  universalLower : ∀ f : AdmissibleFactor P, radius ≤ FactorError P d f.value

/-- CONSTRUCTOR: uses computed fiber minima, not a supplied optimum. -/
def constructOptimalFactor (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (hc : ∀ c, CatalogNonempty P c) : OptimalFactor P d where
  factor := minimizingFactor P d hc
  radius := GlobalRadius P d hc
  nonnegative := globalRadius_nonnegative P d hc
  attains := TDR_T2_exact_radius_attained P d hc
  universalLower := globalRadius_le_every_factor P d hc

theorem optimal_radius_unique (P : FiniteCenterPackage X Q R)
    (d : NonnegativeLoss R R) (u v : OptimalFactor P d) : u.radius = v.radius := by
  apply le_antisymm
  · rw [← v.attains]; exact u.universalLower v.factor
  · rw [← u.attains]; exact v.universalLower u.factor

theorem fiberSourceList_nonempty (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (c : Reached P.q) : fiberSourceList P c ≠ [] := by
  intro he
  rcases reached_surjective P.q c with ⟨x, hx⟩
  have hm := (mem_fiberSourceList_iff P c x).2 hx
  rw [he] at hm
  cases hm

/-- An exact worst output, computed from a NONEMPTY reached fiber. -/
def fiberWorstSource (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (c : Reached P.q) (v : R) :
    {x : X // reachedMap P.q x = c ∧ d.loss v (P.h x) = CenterError P d c v} := by
  let w := maximizeList (fun x => d.loss v (P.h x))
    (fiberSourceList P c) (fiberSourceList_nonempty P c)
  exact ⟨w.value, (mem_fiberSourceList_iff P c w.value).1 w.member,
    maxRat0_map_attained _ _ (fiberSourceList_nonempty P c)
      (fun x _ => d.nonnegative v (P.h x))⟩

structure CriticalFiberWitness (P : FiniteCenterPackage X Q R)
    (d : NonnegativeLoss R R) (radius : Rat) where
  fiber : Reached P.q
  outputWitness : ∀ v, Allowed P fiber v →
    {x : X // reachedMap P.q x = fiber ∧ radius ≤ d.loss v (P.h x)}

/-- Nonempty source supplies an actual maximally obstructing fiber. Each allowed
center carries an actual output attaining its fiber loss, even when radius=0. -/
def constructCriticalFiber (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (hc : ∀ c, CatalogNonempty P c) (inh : Nonempty X) :
    CriticalFiberWitness P d (GlobalRadius P d hc) := by
  have hne : reachedCover P ≠ [] := by
    intro he
    rcases inh with ⟨x⟩
    have hm := reachedCover_complete P (reachedMap P.q x)
    rw [he] at hm
    cases hm
  let w := maximizeList (fun c => FiberRadius P d c (hc c)) (reachedCover P) hne
  have hw : FiberRadius P d w.value (hc w.value) = GlobalRadius P d hc :=
    maxRat0_map_attained _ _ hne (fun c _ => centerError_nonnegative P d c _)
  refine ⟨w.value, ?_⟩
  intro v hv
  let x := fiberWorstSource P d w.value v
  refine ⟨x.val, x.property.1, ?_⟩
  rw [x.property.2, ← hw]
  exact fiberRadius_le_centerError P d w.value (hc w.value) v hv

/-- Finite obstruction certificate itself refutes any strictly smaller bound. -/
theorem criticalFiber_lower_bound (P : FiniteCenterPackage X Q R)
    (d : NonnegativeLoss R R) (r : Rat) (w : CriticalFiberWitness P d r)
    (f : AdmissibleFactor P) : r ≤ FactorError P d f.value := by
  let x := w.outputWitness (f.value w.fiber) (f.allowed w.fiber)
  have he := source_loss_le_factorError P d f.value x.val
  rw [x.property.1] at he
  exact le_trans x.property.2 he

/-- The output type never assigns radius zero to a catalog-infeasible problem. -/
inductive RadiusDecision (P : FiniteCenterPackage X Q R)
    (d : NonnegativeLoss R R) : Type where
  | emptySource (empty : X → False) (solution : OptimalFactor P d)
      (zero : solution.radius = 0)
  | feasible (inhabited : Nonempty X) (solution : OptimalFactor P d)
      (lowerWitness : CriticalFiberWitness P d solution.radius)
  | infeasible (fiber : Reached P.q) (emptyCatalog : ∀ v, ¬ Allowed P fiber v)

theorem factorError_empty (P : FiniteCenterPackage X Q R) (d : NonnegativeLoss R R)
    (empty : X → False) (phi : Reached P.q → R) : FactorError P d phi = 0 := by
  have he : P.source.elements = [] := by
    cases hs : P.source.elements with
    | nil => rfl
    | cons x xs => exact False.elim (empty x)
  simp [FactorError, he, maxRat0]

/-- Full radius decision is derived from the already constructed finite catalog
search. No positive/negative branch is accepted as user-supplied optimality. -/
def decideRadius (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) : RadiusDecision P d :=
  match decideCatalogFeasibility P with
  | .emptySource empty =>
    let hc : ∀ c, CatalogNonempty P c := fun c => False.elim (emptyReachedElim P.q empty c)
    let sol := constructOptimalFactor P d hc
    .emptySource empty sol (by rw [← sol.attains]; exact factorError_empty P d empty sol.factor.value)
  | .feasible inh phi hphi =>
    let hc : ∀ c, CatalogNonempty P c := fun c => ⟨phi c, (hphi c).1⟩
    .feasible inh (constructOptimalFactor P d hc) (constructCriticalFiber P d hc inh)
  | .infeasible c hn =>
    .infeasible c (by intro v hv; exact hn v hv (by intro _ _; trivial))

theorem empty_catalog_blocks_admissible (P : FiniteCenterPackage X Q R)
    (c : Reached P.q) (hn : ∀ v, ¬ Allowed P c v) : ¬ Nonempty (AdmissibleFactor P) := by
  rintro ⟨f⟩
  exact hn (f.value c) (f.allowed c)

theorem TDR_T2_constructive_exact_finite_radius (P : FiniteCenterPackage X Q R)
    [DecidableEq Q] (d : NonnegativeLoss R R) (hc : ∀ c, CatalogNonempty P c) :
    ∃ f : AdmissibleFactor P,
      FactorError P d f.value = GlobalRadius P d hc ∧
      ∀ g : AdmissibleFactor P, GlobalRadius P d hc ≤ FactorError P d g.value :=
  ⟨minimizingFactor P d hc, TDR_T2_exact_radius_attained P d hc,
    globalRadius_le_every_factor P d hc⟩

end SixBirdsBH.Interior.Tolerance
