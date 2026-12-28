import SixBirdsBH.Information.DeterministicDeficit

noncomputable section
namespace SixBirdsBH.Information
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Actual finite kernel composition, with a point-law zeroth iterate. -/
def kernelPower (M : X → FiniteLaw X) : ℕ → X → FiniteLaw X
  | 0, x => FiniteLaw.point x
  | t + 1, x => (M x).mixture (kernelPower M t)

def futureReadout (M : X → FiniteLaw X) (q : X → Y) (lag : ℕ) (x : X) : FiniteLaw Y :=
  (kernelPower M lag x).push q

/-- Fixed finite alphabet instance of Foundations III Theorem 8, with the
lagged micro-future distribution constructed from a normalized kernel. -/
theorem finite_markov_loss_decomposition (μ : FiniteLaw X) (M : X → FiniteLaw X)
    (q : X → Y) (lag : ℕ) (K : Y → FiniteLaw Y) :
    predictiveLoss μ q (futureReadout M q lag) K =
      intrinsicDeficit μ q (futureReadout M q lag) +
        misspecification μ q (futureReadout M q lag) K :=
  markov_kl_decomposition μ q (futureReadout M q lag) K

/-- Any declared admissible class containing the constructed true conditional
kernel has an attained minimum. No convexity of the class is required. -/
theorem finite_markov_minimum (μ : FiniteLaw X) (M : X → FiniteLaw X)
    (q : X → Y) (lag : ℕ) (admissible : (Y → FiniteLaw Y) → Prop)
    (htrue : admissible (μ.conditional q (futureReadout M q lag))) :
    ∃ K, admissible K ∧
      predictiveLoss μ q (futureReadout M q lag) K = intrinsicDeficit μ q (futureReadout M q lag) ∧
      ∀ K', admissible K' → predictiveLoss μ q (futureReadout M q lag) K ≤
        predictiveLoss μ q (futureReadout M q lag) K' := by
  refine ⟨μ.conditional q (futureReadout M q lag), htrue, rfl, ?_⟩
  intro K' _
  exact intrinsicDeficit_le_loss μ q (futureReadout M q lag) K'

end SixBirdsBH.Information
