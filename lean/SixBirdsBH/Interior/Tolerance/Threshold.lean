import SixBirdsBH.Interior.Tolerance.Diameter

namespace SixBirdsBH.Interior.Tolerance
variable {X Q R : Type}

/-- Threshold feasibility and the computed optimum agree at every nonnegative
threshold. This relates Phase 1 relation search to Phase 2 optimization. -/
theorem radius_threshold_iff_descent (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (hc : ∀ c, CatalogNonempty P c) (eta : RadiusThreshold) :
    GlobalRadius P d hc ≤ eta.value ↔
      Nonempty (ApproximateFactor P (fun a b => d.loss a b ≤ eta.value)) := by
  constructor
  · intro hr
    let f := minimizingFactor P d hc
    refine ⟨⟨f.value, f.allowed, ?_⟩⟩
    apply (factorError_le_iff P d f.value eta.value eta.nonnegative).1
    rw [TDR_T2_exact_radius_attained]
    exact hr
  · rintro ⟨f⟩
    exact le_trans (globalRadius_le_every_factor P d hc ⟨f.value, f.allowed⟩)
      ((factorError_le_iff P d f.value eta.value eta.nonnegative).2 f.respects)

end SixBirdsBH.Interior.Tolerance
