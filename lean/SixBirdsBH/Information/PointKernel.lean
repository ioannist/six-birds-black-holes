import SixBirdsBH.Information.PointMismatch

noncomputable section
open scoped ENNReal
namespace SixBirdsBH.Information
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- A deterministic proposed macro law has zero misspecification precisely
when every supported deterministic micro-future follows it. This does not
assume zero intrinsic deficit for the enlarged ensemble host. -/
theorem misspecification_point_zero_iff (μ : FiniteLaw X) (q : X → Y)
    (next : X → Z) (a : Y → Z) :
    misspecification μ q (fun x => FiniteLaw.point (next x)) (fun y => FiniteLaw.point (a y))=0 ↔
      ∀ x,0 < μ.mass x → next x=a (q x) := by
  constructor
  · intro h x hx
    have hy : 0 < (μ.push q).mass (q x) := lt_of_lt_of_le hx (μ.mass_le_push q x)
    have hk := (weightedKL_eq_zero_iff _ _ _).mp h (q x) hy
    have hs := micro_supported_by_conditional μ q (fun x => FiniteLaw.point (next x)) x hx
    rw [hk] at hs
    exact (point_supported_iff _ _).mp hs
  · intro h
    have hl : predictiveLoss μ q (fun x => FiniteLaw.point (next x)) (fun y => FiniteLaw.point (a y))=0 := by
      apply (weightedKL_eq_zero_iff _ _ _).mpr
      intro x hx
      rw [h x hx]
    have he := markov_kl_decomposition μ q (fun x => FiniteLaw.point (next x))
      (fun y => FiniteLaw.point (a y))
    rw [hl] at he
    exact (add_eq_zero.mp he.symm).2

end SixBirdsBH.Information
