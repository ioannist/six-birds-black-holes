import SixBirdsBH.Interior.Tolerance.RadiusWitness

namespace SixBirdsBH.Interior.Tolerance
variable {X Q R : Type}

def FiberDiameter (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : RationalDissimilarity R) (c : Reached P.q) : Rat :=
  maxRat0 ((fiberSourceList P c).flatMap (fun x =>
    (fiberSourceList P c).map (fun y => d.dist (P.h x) (P.h y))))

def GlobalDiameter (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : RationalDissimilarity R) : Rat :=
  maxRat0 ((reachedCover P).map (FiberDiameter P d))

theorem fiberDiameter_nonnegative (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : RationalDissimilarity R) (c : Reached P.q) : 0 ≤ FiberDiameter P d c :=
  maxRat0_nonnegative _

theorem globalDiameter_nonnegative (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : RationalDissimilarity R) : 0 ≤ GlobalDiameter P d := maxRat0_nonnegative _

theorem pair_le_fiberDiameter (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : RationalDissimilarity R) (c : Reached P.q) (x y : X)
    (hx : reachedMap P.q x = c) (hy : reachedMap P.q y = c) :
    d.dist (P.h x) (P.h y) ≤ FiberDiameter P d c := by
  apply le_maxRat0_of_mem
  exact List.mem_flatMap.mpr ⟨x, (mem_fiberSourceList_iff P c x).2 hx,
    List.mem_map.mpr ⟨y, (mem_fiberSourceList_iff P c y).2 hy, rfl⟩⟩

theorem fiberDiameter_le_iff (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : RationalDissimilarity R) (c : Reached P.q) (b : Rat) (hb : 0 ≤ b) :
    FiberDiameter P d c ≤ b ↔
      ∀ x y, reachedMap P.q x = c → reachedMap P.q y = c →
        d.dist (P.h x) (P.h y) ≤ b := by
  constructor
  · intro h x y hx hy
    exact le_trans (pair_le_fiberDiameter P d c x y hx hy) h
  · intro h
    apply maxRat0_le _ _ hb
    intro z hz
    rcases List.mem_flatMap.mp hz with ⟨x, hx, hz⟩
    rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
    exact h x y ((mem_fiberSourceList_iff P c x).1 hx)
      ((mem_fiberSourceList_iff P c y).1 hy)

theorem fiberDiameter_le_global (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : RationalDissimilarity R) (c : Reached P.q) :
    FiberDiameter P d c ≤ GlobalDiameter P d :=
  le_maxRat0_of_mem _ _ (List.mem_map.mpr ⟨c, reachedCover_complete P c, rfl⟩)

/-- Denominator-free sharp lower bound. Only here is triangle needed. -/
theorem diameter_le_twice_every_factor (P : FiniteCenterPackage X Q R)
    [DecidableEq Q] (d : RationalPseudometric R) (f : AdmissibleFactor P) :
    GlobalDiameter P d.toRationalDissimilarity ≤
      FactorError P (dissimilarityLoss d.toRationalDissimilarity) f.value +
      FactorError P (dissimilarityLoss d.toRationalDissimilarity) f.value := by
  let loss := dissimilarityLoss d.toRationalDissimilarity
  let e := FactorError P loss f.value
  have hn : 0 ≤ e + e := add_nonneg (factorError_nonnegative P loss f.value)
    (factorError_nonnegative P loss f.value)
  apply maxRat0_le _ _ hn
  intro v hv
  rcases List.mem_map.mp hv with ⟨c, _, rfl⟩
  apply (fiberDiameter_le_iff P d.toRationalDissimilarity c (e+e) hn).2
  intro x y hx hy
  have h1 : d.dist (P.h x) (f.value c) ≤ e := by
    rw [d.symmetric]
    have hh := source_loss_le_factorError P loss f.value x
    rw [hx] at hh
    exact hh
  have h2 : d.dist (f.value c) (P.h y) ≤ e := by
    have hh := source_loss_le_factorError P loss f.value y
    rw [hy] at hh
    exact hh
  exact le_trans (d.triangle _ _ _) (add_le_add h1 h2)

/-- The upper bound needs an allowed output representative; triangle is unused. -/
theorem radius_le_diameter_of_representatives (P : FiniteCenterPackage X Q R)
    [DecidableEq Q] (d : RationalDissimilarity R)
    (hc : ∀ c, CatalogNonempty P c) (rep : AdmissibleOutputRepresentative P) :
    GlobalRadius P (dissimilarityLoss d) hc ≤ GlobalDiameter P d := by
  apply maxRat0_le _ _ (globalDiameter_nonnegative P d)
  intro v hv
  rcases List.mem_map.mp hv with ⟨c, _, rfl⟩
  rcases rep c with ⟨x, hx, ha⟩
  apply le_trans (fiberRadius_le_centerError P (dissimilarityLoss d) c (hc c) (P.h x) ha)
  apply (centerError_le_iff P (dissimilarityLoss d) c (P.h x) _
    (globalDiameter_nonnegative P d)).2
  intro y hy
  exact le_trans (pair_le_fiberDiameter P d c x y hx hy) (fiberDiameter_le_global P d c)

/-- D ≤ R+R and R ≤ D are the arithmetic-independent rational normal form
of D/2 ≤ R ≤ D. Both hypotheses remain explicit. -/
theorem TDR_T3_sharp_diameter_sandwich (P : FiniteCenterPackage X Q R)
    [DecidableEq Q] (d : RationalPseudometric R)
    (hc : ∀ c, CatalogNonempty P c) (rep : AdmissibleOutputRepresentative P) :
    GlobalDiameter P d.toRationalDissimilarity ≤
      GlobalRadius P (dissimilarityLoss d.toRationalDissimilarity) hc +
      GlobalRadius P (dissimilarityLoss d.toRationalDissimilarity) hc ∧
    GlobalRadius P (dissimilarityLoss d.toRationalDissimilarity) hc ≤
      GlobalDiameter P d.toRationalDissimilarity := by
  constructor
  · have h := diameter_le_twice_every_factor P d
      (minimizingFactor P (dissimilarityLoss d.toRationalDissimilarity) hc)
    simpa only [TDR_T2_exact_radius_attained] using h
  · exact radius_le_diameter_of_representatives P d.toRationalDissimilarity hc rep

end SixBirdsBH.Interior.Tolerance
