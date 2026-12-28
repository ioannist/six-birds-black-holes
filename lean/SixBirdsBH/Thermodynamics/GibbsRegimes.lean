import SixBirdsBH.Thermodynamics.GibbsLimits
import SixBirdsBH.Thermodynamics.GibbsEndpoints
import SixBirdsBH.Thermodynamics.GibbsPrice
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! Actual constrained entropy supremum, five regimes and derivatives.
No temperature calibration, geometric area or gravitational law is assumed. -/
noncomputable section
open scoped BigOperators Topology ENNReal
open Filter Set
namespace SixBirdsBH.Thermodynamics.GibbsRegimes
open SixBirdsBH.Thermodynamics.GibbsCore
open SixBirdsBH.Thermodynamics.GibbsLimits
open SixBirdsBH.Thermodynamics.GibbsDifferential
open SixBirdsBH.Thermodynamics.GibbsEndpoints
open SixBirdsBH.Thermodynamics.GibbsPrice
variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]

def uniformCost (u : K → ℝ) : ℝ := meanCost (FiniteLaw.uniform K) u

def activeBudgets (u : K → ℝ) : Set ℝ := Ioo (groundEnergy u) (uniformCost u)

theorem uniformCost_gt_ground (u : K → ℝ) (hu : ∃ i j,u i≠u j) :
    groundEnergy u<uniformCost u := by
  have hs := gibbs_mean_strictly_above_ground u
    ((excited_nonempty_iff_nonconstant u).mpr hu) 0
  rwa [gibbs_zero_uniform] at hs

theorem active_price_existsUnique (u : K → ℝ) (hu : ∃ i j,u i≠u j)
    (b : ℝ) (hb : b∈activeBudgets u) :
    ∃! lam : ℝ,0<lam ∧ meanCost (gibbs u lam) u=b := by
  have hlow : ∀ᶠ x : ℝ in atTop,meanCost (gibbs u x) u<b :=
    (meanCost_tendsto_ground u).eventually (gt_mem_nhds hb.1)
  obtain ⟨a,ha⟩ := eventually_atTop.mp hlow
  let t : ℝ := max 1 a
  have ht : 0<t := lt_of_lt_of_le (by norm_num) (le_max_left 1 a)
  have htb : meanCost (gibbs u t) u<b := ha t (le_max_right _ _)
  have h0b : b< meanCost (gibbs u 0) u := by
    rw [gibbs_zero_uniform]
    exact hb.2
  obtain ⟨lam,hlam,hC⟩ := intermediate_value_Icc' ht.le (mean_continuous u).continuousOn
    ⟨htb.le,h0b.le⟩
  have hl : 0<lam := by
    by_contra hn
    have he : lam=0 := le_antisymm (le_of_not_gt hn) hlam.1
    have h0 : meanCost (gibbs u 0) u=b := by simpa only [he] using hC
    linarith
  refine ⟨lam,⟨hl,hC⟩,?_⟩
  intro x hx
  exact (mean_strictAnti u hu).injective (hx.2.trans hC.symm)

theorem actual_price_active (u : K → ℝ) (hu : ∃ i j,u i≠u j)
    (b : ℝ) (hb : b∈activeBudgets u) :
    0< inverseMean u b ∧ meanCost (gibbs u (inverseMean u b)) u=b := by
  obtain ⟨lam,hl,_⟩ := active_price_existsUnique u hu b hb
  have hp : inverseMean u b=lam := by
    rw [← hl.2,price_at_mean u hu lam]
  rw [hp]
  exact hl

theorem actual_gibbs_budget_unique (u : K → ℝ) (lam b : ℝ)
    (hlam : 0≤lam) (hC : meanCost (gibbs u lam) u=b) (p : FiniteLaw K)
    (hp : meanCost p u≤b) :
    p.entropy≤(gibbs u lam).entropy ∧ (p.entropy=(gibbs u lam).entropy ↔ p=gibbs u lam) := by
  exact GibbsVariational.gibbs_budget_unique p (gibbs u lam) u lam (Real.log (partition u lam)) b
    (gibbs_positive u lam) (gibbs_log u lam) hlam hp hC.le (by
      change lam*(meanCost (gibbs u lam) u-b)=0
      rw [hC]
      ring)

def budgetEntropies (u : K → ℝ) (b : ℝ) : Set ℝ :=
  {v | ∃ p : FiniteLaw K,meanCost p u≤b ∧ p.entropy=v}

def maxEntropy (u : K → ℝ) (b : ℝ) : ℝ := sSup (budgetEntropies u b)

theorem maxEntropy_of_optimizer (u : K → ℝ) (b : ℝ) (q : FiniteLaw K)
    (hq : meanCost q u≤b) (hmax : ∀ p : FiniteLaw K,meanCost p u≤b → p.entropy≤q.entropy) :
    maxEntropy u b=q.entropy := by
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨q,hq,rfl⟩
  · rintro v ⟨p,hp,rfl⟩
    exact hmax p hp

theorem actual_gibbs_entropy (u : K → ℝ) (lam : ℝ) :
    (gibbs u lam).entropy=lam*meanCost (gibbs u lam) u+Real.log (partition u lam) := by
  have he := GibbsVariational.gibbs_self_identity (gibbs u lam) u lam
    (Real.log (partition u lam)) (gibbs_positive u lam) (gibbs_log u lam)
  change 0= -(gibbs u lam).entropy+lam*meanCost (gibbs u lam) u+Real.log (partition u lam) at he
  linarith

theorem maxEntropy_active (u : K → ℝ) (hu : ∃ i j,u i≠u j)
    (b : ℝ) (hb : b∈activeBudgets u) : maxEntropy u b=dualValue u b := by
  have hp := actual_price_active u hu b hb
  rw [maxEntropy_of_optimizer u b (gibbs u (inverseMean u b)) hp.2.le
    (fun p h => (actual_gibbs_budget_unique u _ b hp.1.le hp.2 p h).1)]
  rw [actual_gibbs_entropy,hp.2]
  rfl

/-- The supremum of actual feasible entropies, rather than just the dual
formula, has derivative equal to its uniquely constructed positive inverseMean. -/
theorem maxEntropy_hasDerivAt_active (u : K → ℝ) (hu : ∃ i j,u i≠u j)
    (b : ℝ) (hb : b∈activeBudgets u) : HasDerivAt (maxEntropy u) (inverseMean u b) b := by
  have hp := actual_price_active u hu b hb
  have hd := dualValue_hasDerivAt_mean u hu (inverseMean u b)
  rw [hp.2] at hd
  apply hd.congr_of_eventuallyEq
  have hnh : activeBudgets u∈𝓝 b := isOpen_Ioo.mem_nhds hb
  filter_upwards [hnh] with y hy
  exact maxEntropy_active u hu y hy

theorem price_hasDerivAt_active (u : K → ℝ) (hu : ∃ i j,u i≠u j)
    (b : ℝ) (hb : b∈activeBudgets u) :
    HasDerivAt (inverseMean u) (-(variance (gibbs u (inverseMean u b)) u)⁻¹) b := by
  have hd := price_hasDerivAt_mean u hu (inverseMean u b)
  rw [(actual_price_active u hu b hb).2] at hd
  exact hd

theorem no_finite_ground_price (u : K → ℝ) (hu : ∃ i j,u i≠u j) (lam : ℝ) :
    meanCost (gibbs u lam) u≠groundEnergy u :=
  ne_of_gt (gibbs_mean_strictly_above_ground u ((excited_nonempty_iff_nonconstant u).mpr hu) lam)

theorem maxEntropy_ground (u : K → ℝ) :
    maxEntropy u (groundEnergy u)=Real.log (groundCount u (groundEnergy u)) := by
  rw [maxEntropy_of_optimizer u _ (groundLaw u) (groundLaw_mean u).le
    (fun p hp => by rw [groundLaw_entropy]; exact (ground_endpoint u p hp).1),groundLaw_entropy]

theorem maxEntropy_upper (u : K → ℝ) (b : ℝ) (hb : uniformCost u≤b) :
    maxEntropy u b=(FiniteLaw.uniform K).entropy :=
  maxEntropy_of_optimizer u b (FiniteLaw.uniform K) hb (fun p _ => entropy_le_uniform p)

theorem zero_price_at_uniform_budget (u : K → ℝ) (hu : ∃ i j,u i≠u j) :
    inverseMean u (uniformCost u)=0 := by
  have hp := price_at_mean u hu 0
  rwa [gibbs_zero_uniform] at hp

theorem upper_budget_binding (u : K → ℝ) :
    meanCost (gibbs u 0) u=uniformCost u := by rw [gibbs_zero_uniform]; rfl

theorem upper_budget_strict_slack (u : K → ℝ) (b : ℝ) (hb : uniformCost u<b) :
    meanCost (gibbs u 0) u<b := by rw [upper_budget_binding]; exact hb

end SixBirdsBH.Thermodynamics.GibbsRegimes
