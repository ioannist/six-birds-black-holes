import SixBirdsBH.Interior.Tolerance.RelationalDescent
import SixBirdsBH.Interior.Tolerance.FiniteOptimization

namespace SixBirdsBH.Interior.Tolerance
variable {X Q R : Type}

/-- No cross-fiber constraints: this is the independent admissible product. -/
structure AdmissibleFactor (P : FiniteCenterPackage X Q R) where
  value : Reached P.q → R
  allowed : ∀ c, Allowed P c (value c)

def dissimilarityLoss (d : RationalDissimilarity R) : NonnegativeLoss R R :=
  ⟨d.dist, d.nonnegative⟩

def CenterError (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (c : Reached P.q) (v : R) : Rat :=
  maxRat0 ((fiberSourceList P c).map (fun x => d.loss v (P.h x)))

def FactorError (P : FiniteCenterPackage X Q R) (d : NonnegativeLoss R R)
    (phi : Reached P.q → R) : Rat :=
  maxRat0 (P.source.elements.map (fun x => d.loss (phi (reachedMap P.q x)) (P.h x)))

theorem centerError_nonnegative (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (c : Reached P.q) (v : R) :
    0 ≤ CenterError P d c v := maxRat0_nonnegative _

theorem factorError_nonnegative (P : FiniteCenterPackage X Q R)
    (d : NonnegativeLoss R R) (phi : Reached P.q → R) :
    0 ≤ FactorError P d phi := maxRat0_nonnegative _

theorem centerError_le_iff (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (c : Reached P.q) (v : R) (eta : Rat) (he : 0 ≤ eta) :
    CenterError P d c v ≤ eta ↔
      ∀ x, reachedMap P.q x = c → d.loss v (P.h x) ≤ eta := by
  rw [CenterError, maxRat0_le_iff _ _ he]
  constructor
  · intro h x hx
    exact h _ (List.mem_map.mpr ⟨x, (mem_fiberSourceList_iff P c x).2 hx, rfl⟩)
  · intro h z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    exact h x ((mem_fiberSourceList_iff P c x).1 hx)

theorem factorError_le_iff (P : FiniteCenterPackage X Q R)
    (d : NonnegativeLoss R R) (phi : Reached P.q → R) (eta : Rat) (he : 0 ≤ eta) :
    FactorError P d phi ≤ eta ↔
      ∀ x, d.loss (phi (reachedMap P.q x)) (P.h x) ≤ eta := by
  rw [FactorError, maxRat0_le_iff _ _ he]
  constructor
  · intro h x
    exact h _ (List.mem_map.mpr ⟨x, P.source.complete x, rfl⟩)
  · intro h z hz
    rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
    exact h x

theorem source_loss_le_centerError (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (c : Reached P.q) (v : R) (x : X)
    (hx : reachedMap P.q x = c) : d.loss v (P.h x) ≤ CenterError P d c v :=
  (centerError_le_iff P d c v _ (centerError_nonnegative P d c v)).1 (le_refl _) x hx

theorem source_loss_le_factorError (P : FiniteCenterPackage X Q R)
    (d : NonnegativeLoss R R) (phi : Reached P.q → R) (x : X) :
    d.loss (phi (reachedMap P.q x)) (P.h x) ≤ FactorError P d phi :=
  (factorError_le_iff P d phi _ (factorError_nonnegative P d phi)).1 (le_refl _) x

theorem centerError_le_factorError (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (phi : Reached P.q → R) (c : Reached P.q) :
    CenterError P d c (phi c) ≤ FactorError P d phi := by
  apply (centerError_le_iff P d c (phi c) _ (factorError_nonnegative P d phi)).2
  intro x hx
  rw [← hx]
  exact source_loss_le_factorError P d phi x

theorem catalogNonempty_list_ne_nil (P : FiniteCenterPackage X Q R)
    (c : Reached P.q) (hc : CatalogNonempty P c) : P.centers c ≠ [] := by
  intro hn
  rcases hc with ⟨v, hv⟩
  change v ∈ P.centers c at hv
  rw [hn] at hv
  cases hv

def fiberMinimum (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (c : Reached P.q) (hc : CatalogNonempty P c) :
    ListMinimum (CenterError P d c) (P.centers c) :=
  minimizeList (CenterError P d c) (P.centers c) (catalogNonempty_list_ne_nil P c hc)

def FiberRadius (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (c : Reached P.q) (hc : CatalogNonempty P c) : Rat :=
  CenterError P d c (fiberMinimum P d c hc).value

def GlobalRadius (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (hc : ∀ c, CatalogNonempty P c) : Rat :=
  maxRat0 ((reachedCover P).map (fun c => FiberRadius P d c (hc c)))

def minimizingFactor (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (hc : ∀ c, CatalogNonempty P c) : AdmissibleFactor P where
  value := fun c => (fiberMinimum P d c (hc c)).value
  allowed := fun c => (fiberMinimum P d c (hc c)).member

theorem fiberRadius_le_centerError (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (c : Reached P.q) (hc : CatalogNonempty P c)
    (v : R) (hv : Allowed P c v) : FiberRadius P d c hc ≤ CenterError P d c v :=
  (fiberMinimum P d c hc).lower v hv

theorem globalRadius_nonnegative (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (hc : ∀ c, CatalogNonempty P c) :
    0 ≤ GlobalRadius P d hc := maxRat0_nonnegative _

theorem fiberRadius_le_globalRadius (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (hc : ∀ c, CatalogNonempty P c) (c : Reached P.q) :
    FiberRadius P d c (hc c) ≤ GlobalRadius P d hc :=
  le_maxRat0_of_mem _ _ (List.mem_map.mpr ⟨c, reachedCover_complete P c, rfl⟩)

/-- Universal lower bound against EVERY admissible factor, not just the
algorithm's selected one. -/
theorem globalRadius_le_every_factor (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (hc : ∀ c, CatalogNonempty P c)
    (f : AdmissibleFactor P) : GlobalRadius P d hc ≤ FactorError P d f.value := by
  apply maxRat0_le _ _ (factorError_nonnegative P d f.value)
  intro z hz
  rcases List.mem_map.mp hz with ⟨c, _, rfl⟩
  exact le_trans (fiberRadius_le_centerError P d c (hc c) (f.value c) (f.allowed c))
    (centerError_le_factorError P d f.value c)

theorem minimizingFactor_error_le (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (hc : ∀ c, CatalogNonempty P c) :
    FactorError P d (minimizingFactor P d hc).value ≤ GlobalRadius P d hc := by
  apply (factorError_le_iff P d _ _ (globalRadius_nonnegative P d hc)).2
  intro x
  exact le_trans (source_loss_le_centerError P d _ _ x rfl)
    (fiberRadius_le_globalRadius P d hc (reachedMap P.q x))

theorem TDR_T2_exact_radius_attained (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (hc : ∀ c, CatalogNonempty P c) :
    FactorError P d (minimizingFactor P d hc).value = GlobalRadius P d hc :=
  le_antisymm (minimizingFactor_error_le P d hc)
    (globalRadius_le_every_factor P d hc (minimizingFactor P d hc))

def ThresholdFactorSet (P : FiniteCenterPackage X Q R) (d : NonnegativeLoss R R)
    (eta : RadiusThreshold) (f : AdmissibleFactor P) : Prop :=
  FactorError P d f.value ≤ eta.value

/-- Exact product description; no factor needs to minimize each fiber. -/
theorem TDR_T2_threshold_product (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (eta : RadiusThreshold) (f : AdmissibleFactor P) :
    ThresholdFactorSet P d eta f ↔
      ∀ c, CenterError P d c (f.value c) ≤ eta.value := by
  constructor
  · intro h c
    exact le_trans (centerError_le_factorError P d f.value c) h
  · intro h
    apply (factorError_le_iff P d f.value eta.value eta.nonnegative).2
    intro x
    exact le_trans (source_loss_le_centerError P d _ _ x rfl) (h (reachedMap P.q x))

theorem TDR_T2_all_global_optimizers (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (hc : ∀ c, CatalogNonempty P c)
    (f : AdmissibleFactor P) :
    FactorError P d f.value = GlobalRadius P d hc ↔
      ∀ c, CenterError P d c (f.value c) ≤ GlobalRadius P d hc := by
  constructor
  · intro he c
    rw [← he]
    exact centerError_le_factorError P d f.value c
  · intro hf
    apply le_antisymm
    · exact (TDR_T2_threshold_product P d
        ⟨GlobalRadius P d hc, globalRadius_nonnegative P d hc⟩ f).2 hf
    · exact globalRadius_le_every_factor P d hc f

end SixBirdsBH.Interior.Tolerance
