import SixBirdsBH.Thermodynamics.GibbsShadow

/-! Finite one-row Dictionary T2 Gibbs duality. The cost array is independently
declared on the finite catalog. These are entropy-budget theorems; no mass,
geometric area, Hawking temperature or Schwarzschild branch is identified. -/
noncomputable section
open scoped ENNReal
namespace SixBirdsBH.Thermodynamics.Gibbs
open GibbsCore GibbsLimits GibbsDifferential GibbsEndpoints GibbsPrice GibbsRegimes GibbsShadow
variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]

/-- Actual extended-real KL identity for the normalized exponential law,
including competitors with zero masses. No logarithmic recognition field
or prescribed optimizer is supplied to this theorem. -/
theorem actual_KL_identity (p : FiniteLaw K) (u : K → ℝ) (lam : ℝ) :
    Information.kl p (gibbs u lam)=ENNReal.ofReal
      (-p.entropy+lam*meanCost p u+Real.log (partition u lam)) := by
  have hs : Information.SupportedBy p (gibbs u lam) :=
    fun i hi => False.elim ((ne_of_gt (gibbs_positive u lam i)) hi)
  rw [Information.kl_eq_ofReal_logSum p (gibbs u lam) hs]
  congr 1
  exact GibbsVariational.gibbs_KL_identity p (gibbs u lam) u lam
    (Real.log (partition u lam)) (gibbs_positive u lam) (gibbs_log u lam)

/-- The original active regime: constructed positive finite shadow price,
actual unique feasible optimum and both requested analytic derivatives. -/
theorem actual_active_theory (u : K → ℝ) (hu : ∃ i j,u i≠u j)
    (b : ℝ) (hb : b∈activeBudgets u) :
    ∃ lam : ℝ,0<lam ∧ finiteShadowPrice u hu b=some lam ∧
      meanCost (gibbs u lam) u=b ∧ HasDerivAt (maxEntropy u) lam b ∧
      HasDerivAt (inverseMean u) (-(variance (gibbs u lam) u)⁻¹) b ∧
      ∀ p : FiniteLaw K,meanCost p u≤b →
        p.entropy≤(gibbs u lam).entropy ∧
          (p.entropy=(gibbs u lam).entropy ↔ p=gibbs u lam) := by
  have hp := actual_price_active u hu b hb
  have hs := finite_shadow_active u hu b hb
  have ho := finite_shadow_optimizer u hu b (inverseMean u b) hs
  exact ⟨inverseMean u b,hp.1,hs,hp.2,maxEntropy_hasDerivAt_active u hu b hb,
    price_hasDerivAt_active u hu b hb,ho.2.2.2⟩

/-- All five cap-budget regimes, with the below-minimum case stated as
infeasibility and the zero-temperature endpoint assigned no finite price.
The raw inverse of mean cost is used only in the active regime. -/
theorem five_budget_regimes (u : K → ℝ) (hu : ∃ i j,u i≠u j) (b : ℝ) :
    (b<groundEnergy u → ¬∃ p : FiniteLaw K,meanCost p u≤b) ∧
    (b=groundEnergy u → maxEntropy u b=Real.log (groundCount u (groundEnergy u)) ∧
      finiteShadowPrice u hu b=none) ∧
    (b∈activeBudgets u → ∃! lam : ℝ,0<lam ∧ meanCost (gibbs u lam) u=b) ∧
    (b=uniformCost u → finiteShadowPrice u hu b=some 0 ∧
      meanCost (gibbs u 0) u=b ∧ maxEntropy u b=(FiniteLaw.uniform K).entropy) ∧
    (uniformCost u<b → finiteShadowPrice u hu b=some 0 ∧
      meanCost (gibbs u 0) u<b ∧ maxEntropy u b=(FiniteLaw.uniform K).entropy) := by
  refine ⟨infeasible_below_ground u b,?_,active_price_existsUnique u hu b,?_,?_⟩
  · rintro rfl
    exact ⟨maxEntropy_ground u,finite_shadow_ground u hu⟩
  · rintro rfl
    exact ⟨finite_shadow_upper u hu _ le_rfl,upper_budget_binding u,maxEntropy_upper u _ le_rfl⟩
  · intro hb
    exact ⟨finite_shadow_upper u hu b hb.le,upper_budget_strict_slack u b hb,
      maxEntropy_upper u b hb.le⟩

end SixBirdsBH.Thermodynamics.Gibbs
