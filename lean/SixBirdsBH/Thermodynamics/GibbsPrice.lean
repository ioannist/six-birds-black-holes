import SixBirdsBH.Thermodynamics.GibbsDifferential
import SixBirdsBH.Thermodynamics.GibbsVariational
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! The unrestricted real inverse of the actual Gibbs mean is constructed
using injectivity. GibbsRegimes proves its positive active-budget range;
GibbsShadow defines the nonnegative cap-budget multiplier separately. -/
noncomputable section
open scoped BigOperators Topology
namespace SixBirdsBH.Thermodynamics.GibbsPrice
open SixBirdsBH.Thermodynamics.GibbsCore
open SixBirdsBH.Thermodynamics.GibbsDifferential
variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]

def inverseMean (u : K → ℝ) : ℝ → ℝ := Function.invFun (fun lam => meanCost (gibbs u lam) u)

theorem price_at_mean (u : K → ℝ) (hu : ∃ i j,u i≠u j) (lam : ℝ) :
    inverseMean u (meanCost (gibbs u lam) u)=lam :=
  Function.leftInverse_invFun (mean_strictAnti u hu).injective lam

theorem mean_continuous (u : K → ℝ) : Continuous (fun lam => meanCost (gibbs u lam) u) :=
  continuous_iff_continuousAt.mpr (fun lam => (mean_hasDerivAt u lam).continuousAt)

theorem gibbs_mass_continuous (u : K → ℝ) (i : K) :
    Continuous (fun lam => (gibbs u lam).mass i) :=
  continuous_iff_continuousAt.mpr (fun lam => (gibbs_mass_hasDerivAt u lam i).continuousAt)

theorem variance_continuous (u : K → ℝ) : Continuous (fun lam => variance (gibbs u lam) u) := by
  unfold variance
  apply continuous_finset_sum
  intro i _
  exact (gibbs_mass_continuous u i).mul ((continuous_const.sub (mean_continuous u)).pow 2)

theorem mean_hasStrictDerivAt (u : K → ℝ) (lam : ℝ) :
    HasStrictDerivAt (fun x => meanCost (gibbs u x) u) (-variance (gibbs u lam) u) lam :=
  hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (Filter.Eventually.of_forall (mean_hasDerivAt u)) (variance_continuous u).neg.continuousAt

/-- Inverse-inverseMean derivative at every reached finite Gibbs mean. Existence
and continuity of this inverse follow from strict differentiability and the
proved strict monotonicity, rather than being fields of a inverseMean record. -/
theorem price_hasDerivAt_mean (u : K → ℝ) (hu : ∃ i j,u i≠u j) (lam : ℝ) :
    HasDerivAt (inverseMean u) (-(variance (gibbs u lam) u)⁻¹) (meanCost (gibbs u lam) u) := by
  have hv : -variance (gibbs u lam) u≠0 :=
    ne_of_lt (neg_neg_of_pos (variance_positive u hu lam))
  have hl : ∀ᶠ x in 𝓝 lam,inverseMean u (meanCost (gibbs u x) u)=x :=
    Filter.Eventually.of_forall (price_at_mean u hu)
  have hd := (mean_hasStrictDerivAt u lam).to_local_left_inverse hv hl
  simpa only [inv_neg] using hd.hasDerivAt

/-- The actual Gibbs entropy, written in dual coordinates. Its relation to
an independently constrained optimum follows from the variational proof. -/
def dualValue (u : K → ℝ) (b : ℝ) : ℝ :=
  inverseMean u b*b+Real.log (partition u (inverseMean u b))

theorem dualValue_hasDerivAt_mean (u : K → ℝ) (hu : ∃ i j,u i≠u j) (lam : ℝ) :
    HasDerivAt (dualValue u) lam (meanCost (gibbs u lam) u) := by
  let b := meanCost (gibbs u lam) u
  have hp := price_hasDerivAt_mean u hu lam
  have he := price_at_mean u hu lam
  have hz : partition u (inverseMean u b)≠0 := ne_of_gt (partition_positive u _)
  have hlog := ((partition_hasDerivAt u (inverseMean u b)).log hz).comp b hp
  have hd := (hp.mul (hasDerivAt_id b)).add hlog
  convert hd using 1
  rw [he]
  simp only [id_eq,mul_one]
  change lam= -(variance (gibbs u lam) u)⁻¹*b+lam+
    (-partition u lam*b)/partition u lam*-(variance (gibbs u lam) u)⁻¹
  have hz0 : partition u lam≠0 := ne_of_gt (partition_positive u lam)
  have hc : (-partition u lam*b)/partition u lam = -b := by
    field_simp [hz0]
  rw [hc]
  ring

end SixBirdsBH.Thermodynamics.GibbsPrice
