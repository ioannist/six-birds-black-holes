import SixBirdsBH.Singularity.Controls
import SixBirdsBH.Singularity.Sustainable

/-! Finite H9 consequences only. Spacetime calibration, curvature,
localization capacities and F36 are separate obligations. -/
namespace SixBirdsBH.Singularity
open SelfCarried
variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- The nonrenewable capability is an actual singleton siphon of both
declared and realized premise systems. This is a consequence of no producer,
and does not substitute a siphon name for the lifetime recurrence. -/
theorem nonrenewable_singleton_siphon (Q : Rules C R) (a : C)
    (hno : ∀ r,Q.output r≠a) : Q.Siphon {a} ∧ Q.RealizedSiphon {a} := by
  constructor <;> intro r hr <;> exact False.elim (hno r (Finset.mem_singleton.mp hr))

/-- Original last-whole bound, with the never-present case represented by
None and the empty target excluded exactly where a finite last is asserted. -/
theorem lastWholeTarget_original_bound {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (a : C) (T : Finset C) (hT : T.Nonempty)
    (hno : ∀ r,O.rules.output r≠a)
    (hreq : ∀ r,O.rules.output r∈T → a∈O.rules.realizedPremises r)
    (r : Nat) (hr : lastWholeTarget ρ a T hT=some r) :
    r≤O.lifetime a+T.sup O.lifetime-1 := by
  have hlt := (lastWholeTarget_some_spec ρ a T hT hno hreq r hr).2.1
  have hs : seedLifetime O B a≤O.lifetime a := by
    unfold seedLifetime
    split_ifs <;> omega
  unfold commonCutoff at hlt
  omega

end SixBirdsBH.Singularity
