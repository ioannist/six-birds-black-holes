import SixBirdsBH.Thermodynamics.GibbsRegimes

/-! Finite cap-budget multiplier, distinct from the unrestricted inverse of
mean cost. None at/below the minimum does not assign a finite inverseMean there;
infeasibility below and nonattainment at the minimum are separate theorems. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Thermodynamics.GibbsShadow
open SixBirdsBH.Thermodynamics.GibbsCore
open SixBirdsBH.Thermodynamics.GibbsLimits
open SixBirdsBH.Thermodynamics.GibbsDifferential
open SixBirdsBH.Thermodynamics.GibbsEndpoints
open SixBirdsBH.Thermodynamics.GibbsPrice
open SixBirdsBH.Thermodynamics.GibbsRegimes
variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]

def finiteShadowPrice (u : K → ℝ) (_hu : ∃ i j,u i≠u j) (b : ℝ) : Option ℝ :=
  if groundEnergy u<b then some (if b<uniformCost u then inverseMean u b else 0) else none

theorem finite_shadow_active (u : K → ℝ) (hu : ∃ i j,u i≠u j) (b : ℝ) (hb : b∈activeBudgets u) :
    finiteShadowPrice u hu b=some (inverseMean u b) := by
  simp only [finiteShadowPrice,if_pos hb.1,if_pos hb.2]

theorem finite_shadow_ground (u : K → ℝ) (hu : ∃ i j,u i≠u j) : finiteShadowPrice u hu (groundEnergy u)=none := by
  simp [finiteShadowPrice]

theorem finite_shadow_below (u : K → ℝ) (hu : ∃ i j,u i≠u j) (b : ℝ) (hb : b<groundEnergy u) :
    finiteShadowPrice u hu b=none ∧ ¬∃ p : FiniteLaw K,meanCost p u≤b := by
  exact ⟨by simp [finiteShadowPrice,not_lt.mpr hb.le],infeasible_below_ground u b hb⟩

theorem finite_shadow_upper (u : K → ℝ) (hu : ∃ i j,u i≠u j)
    (b : ℝ) (hb : uniformCost u≤b) : finiteShadowPrice u hu b=some 0 := by
  have hm : groundEnergy u<b := lt_of_lt_of_le (uniformCost_gt_ground u hu) hb
  simp [finiteShadowPrice,hm,not_lt.mpr hb]

/-- Every actual finite multiplier in this construction is nonnegative,
feasible and complementary-slack, and its normalized Gibbs law is the unique
inequality-budget entropy maximizer. The upper regimes use multiplier zero. -/
theorem finite_shadow_optimizer (u : K → ℝ) (hu : ∃ i j,u i≠u j)
    (b lam : ℝ) (h : finiteShadowPrice u hu b=some lam) :
    0≤lam ∧ meanCost (gibbs u lam) u≤b ∧ lam*(meanCost (gibbs u lam) u-b)=0 ∧
      ∀ p : FiniteLaw K,meanCost p u≤b →
        p.entropy≤(gibbs u lam).entropy ∧
          (p.entropy=(gibbs u lam).entropy ↔ p=gibbs u lam) := by
  unfold finiteShadowPrice at h
  split_ifs at h with hmin hactive
  · have he := Option.some.inj h
    subst lam
    have hp := actual_price_active u hu b ⟨hmin,hactive⟩
    refine ⟨hp.1.le,hp.2.le,?_,?_⟩
    · rw [hp.2]
      ring
    · exact fun p hq => actual_gibbs_budget_unique u _ b hp.1.le hp.2 p hq
  · have he := Option.some.inj h
    subst lam
    rw [gibbs_zero_uniform]
    refine ⟨le_rfl,le_of_not_gt hactive,by ring,?_⟩
    exact fun p _ => ⟨entropy_le_uniform p,entropy_eq_uniform_iff p⟩

/-- Zero-temperature is a proved limit on every catalog coordinate, never
an assertion that the ground optimizer has a finite Gibbs multiplier. -/
theorem ground_price_limit (u : K → ℝ) (hu : ∃ i j,u i≠u j) :
    (∀ lam : ℝ,meanCost (gibbs u lam) u≠groundEnergy u) ∧
      finiteShadowPrice u hu (groundEnergy u)=none ∧
      Tendsto (fun lam : ℝ => meanCost (gibbs u lam) u) atTop (𝓝 (groundEnergy u)) ∧
      ∀ i : K,Tendsto (fun lam : ℝ => (gibbs u lam).mass i) atTop (𝓝 ((groundLaw u).mass i)) := by
  refine ⟨no_finite_ground_price u hu,finite_shadow_ground u hu,meanCost_tendsto_ground u,?_⟩
  intro i
  rw [groundLaw_mass]
  exact gibbs_mass_tendsto_ground u i

end SixBirdsBH.Thermodynamics.GibbsShadow
