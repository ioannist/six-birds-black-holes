import SixBirdsBH.Replica.Gravitational.BohrAbsorption
import SixBirdsBH.Replica.Gravitational.BohrPlusSource

/-! Ground absorption on the actual PLUS perturbation at the fixed
physical tick, uniformly over diary states and reference systems. -/
noncomputable section
open Matrix Finset SixBirdsQGGR
open scoped Matrix BigOperators Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

theorem bohr_total_rate_operator_bound {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) {g Ω : ℝ} (hΩ : 0 < Ω) (i : I) :
    bohrSimpleRate E O g Ω i ≤ g ^ 2 * ‖O‖ ^ 2 := by
  have h := bohr_rate_column_operator_bound (fun j => -E j) Oᴴ g hΩ i
  rw [Matrix.l2_opNorm_conjTranspose] at h
  rw [bohr_simple_rate_eq_transition_sum E O hΩ]
  calc
    _ = ∑ j, bohrSimpleTransitionRate (fun k => -E k) Oᴴ g Ω j i :=
      Finset.sum_congr rfl fun j _ => by
        simp [bohrSimpleTransitionRate, Matrix.conjTranspose_apply, sub_eq_add_neg, add_comm,
          Complex.normSq_eq_norm_sq]
    _ ≤ _ := h

/-- Every fixed simple PLUS draw has a strictly contracting bound at
the specified positive tick, simultaneously for arbitrary diary states
and finite reference carriers. The coefficient uses the source's actual
coupling norm. -/
theorem plus_bohr_excited_population_bound {D : ℕ} (hD : 2 ≤ D) (E : Fin D → ℝ)
    (B : Matrix (Fin D) (Fin D) ℂ) {q Φ g Ω ξ cap δ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hΦ : 0 < Φ) (hg : 0 < g) (hΩ : 0 < Ω)
    (hξ : ξ ∈ Set.Icc 1 2) (hcap : 0 ≤ cap) (hE : ∀ i, E i ∈ Set.Icc 0 cap)
    (hδ : 0 < δ) (hs : Function.Injective (plusBohrEnergy E Φ ξ))
    {R : Type*} [Fintype R] [DecidableEq R] (ρ : Density (R × Fin D)) (n : ℕ) :
    let O := selectedBohrCoupling q (plusBohrCoupling B)
    let C := g ^ 2 * ‖O‖ ^ 2
    let κ := plusBohrGroundRate D q Φ g Ω cap
    let θ := min (1 / 2) (κ * (δ / (1 + δ * C)))
    0 < θ ∧ θ ≤ 1 / 2 ∧
      bohrExcitedPopulation ⟨0, by omega⟩
        (bohrBodyMarginal (bohrTickWithReference (plusBohrEnergy E Φ ξ) O g Ω hδ.le ρ n)) ≤
        (1 - θ) ^ n := by
  let Ep := plusBohrEnergy E Φ ξ
  let O := selectedBohrCoupling q (plusBohrCoupling B)
  let C := g ^ 2 * ‖O‖ ^ 2
  let κ := plusBohrGroundRate D q Φ g Ω cap
  let θ := min (1 / 2) (κ * (δ / (1 + δ * C)))
  let z : Fin D := ⟨0, by omega⟩
  let witness : Fin D := ⟨1, by omega⟩
  have hk : 0 < κ := (plus_bohr_ground_rate_bound hD E B hq₀ hq₁ hΦ hg hΩ hξ hcap hE
    witness (by exact Nat.one_ne_zero)).1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hθ : 0 < θ := lt_min (by norm_num) (mul_pos hk (div_pos hδ (by positivity)))
  have hhalf : θ ≤ 1 / 2 := min_le_left _ _
  have hδθ : θ ≤ κ * (δ / (1 + δ * C)) := min_le_right _ _
  obtain ⟨h0, hEpos⟩ := plus_bohr_energy_bounds (by omega : 0 < D) E hΦ hξ hcap hE
  have hmin (i : Fin D) : Ep z ≤ Ep i := by
    by_cases h : i = z
    · rw [h]
    · have hne : i.val ≠ 0 := fun hv => h (Fin.ext hv)
      have h := (hEpos i hne).1
      change Ep z = 0 at h0
      rw [h0]
      have hD₀ : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
      exact (by unfold plusBohrEpsilon; positivity :
        0 ≤ (1 / (4 * Φ)) * plusBohrEpsilon D / D).trans h
  have hrate (i : Fin D) (hi : i ≠ z) : κ ≤ bohrSimpleTransitionRate Ep O g Ω i z :=
    (plus_bohr_ground_rate_bound hD E B hq₀ hq₁ hΦ hg hΩ hξ hcap hE i
      (fun hv => hi (Fin.ext hv))).2
  have hrow (i : Fin D) (hi : i ≠ z) : θ ≤ bohrTickPopulation Ep O g Ω δ i z :=
    hδθ.trans (bohr_fixed_tick_ground_hazard Ep O g Ω hδ.le hk.le i z hi
      (bohr_total_rate_operator_bound Ep O hΩ i) (hrate i hi))
  change 0 < θ ∧ θ ≤ 1 / 2 ∧
    bohrExcitedPopulation z (bohrBodyMarginal (bohrTickWithReference Ep O g Ω hδ.le ρ n)) ≤ _
  rw [bohr_tick_reference_marginal]
  exact ⟨hθ, hhalf, bohr_excited_population_decay Ep O hΩ hδ.le hs z hmin hθ.le
    (hhalf.trans (by norm_num)) hrow (bohrBodyMarginal ρ) n⟩

#print axioms bohr_total_rate_operator_bound
#print axioms plus_bohr_excited_population_bound

end SixBirdsBH.Replica.Gravitational
