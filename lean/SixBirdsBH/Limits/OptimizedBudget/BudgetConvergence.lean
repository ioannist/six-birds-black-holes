import SixBirdsBH.Limits.EarlyClassical.Return
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! From two distinct actual finite-threshold limits to normalized budget
convergence. The finite carrier/law may change with size. No desired deviation
limit, common probability space or upper bound on the budget is assumed. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget
open SixBirdsBH.Limits.EarlyClassical
universe u

/-- Exact integer CDF comparison, including equality at the threshold. -/
theorem normalized_le_implies_le_floor (x N : ℕ) (beta : ℝ) (hN : 0<N)
    (h : (x : ℝ)/(N : ℝ)≤beta) : x≤Nat.floor (beta*(N : ℝ)) := by
  have hn : (0 : ℝ)<N := by exact_mod_cast hN
  exact Nat.le_floor ((div_le_iff₀ hn).mp h)

/-- Exact strict-tail comparison; no approximation of a floor by its argument. -/
theorem floor_lt_of_normalized_lt (x N : ℕ) (beta : ℝ) (hN : 0<N)
    (hb : 0≤beta) (h : beta<(x : ℝ)/(N : ℝ)) :
    Nat.floor (beta*(N : ℝ))<x := by
  have hn : (0 : ℝ)<N := by exact_mod_cast hN
  exact (Nat.floor_lt (mul_nonneg hb hn.le)).mpr ((lt_div_iff₀ hn).mp h)

private theorem eventMass_or_le {T : Type u} [Fintype T]
    (p : FiniteLaw T) (P Q : T→Prop) :
    eventMass p (fun x=>P x ∨ Q x)≤eventMass p P+eventMass p Q := by
  classical
  unfold eventMass
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hp:P x <;> by_cases hq:Q x <;>
    simp [hp,hq] <;> linarith [p.nonneg x]

/-- The two ACTUAL threshold hypotheses are weaker than the conclusion and
are kept separate. The proof constructs thresholds strictly inside eps and cap,
pays the floor comparison and union bound, and treats the zero-root lower side
as impossible. Initial N=0 values cause no problem because N tends to infinity. -/
theorem budget_converges_from_floor_tails
    (A : ℕ→Type u) [∀j,Fintype (A j)]
    (p : ∀j,FiniteLaw (A j)) (X : ∀j,A j→ℕ) (N : ℕ→ℕ)
    (hN : Tendsto N atTop atTop) (rho cap : ℝ) (hrho : 0≤rho) (hcap : rho<cap)
    (hlower : ∀beta : ℝ,beta∈Set.Ioo 0 cap→beta<rho→
      Tendsto (fun j=>eventMass (p j) (fun x=>X j x≤Nat.floor (beta*(N j : ℝ))))
        atTop (𝓝 0))
    (hupper : ∀beta : ℝ,beta∈Set.Ioo 0 cap → rho<beta→
      Tendsto (fun j=>eventMass (p j) (fun x=>Nat.floor (beta*(N j : ℝ))<X j x))
        atTop (𝓝 0)) :
    ∀eps : ℝ,0<eps→
      Tendsto (fun j=>eventMass (p j)
        (fun x=>eps < |(X j x : ℝ)/(N j : ℝ)-rho|)) atTop (𝓝 0) := by
  intro eps heps
  have hpos : ∀ᶠj in atTop,0<N j := by
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
    omega
  let upper : ℝ := rho+min (eps/2) ((cap-rho)/2)
  have hmin : 0 < min (eps/2) ((cap-rho)/2) := lt_min (by linarith) (by linarith)
  have hur : rho<upper := by dsimp [upper]; linarith
  have huc : upper<cap := by
    have h := min_le_right (eps/2) ((cap-rho)/2)
    dsimp [upper]
    linarith
  have hue : upper<rho+eps := by
    have h := min_le_left (eps/2) ((cap-rho)/2)
    dsimp [upper]
    linarith
  have hu0 : 0<upper := lt_of_le_of_lt hrho hur
  have hup := hupper upper ⟨hu0,huc⟩ hur
  have hnonneg : ∀ᶠj in atTop,0≤eventMass (p j)
      (fun x=>eps < |(X j x : ℝ)/(N j : ℝ)-rho|) :=
    Eventually.of_forall (fun j=>eventMass_nonneg _ _)
  by_cases hr0:rho=0
  · have hbound : ∀ᶠj in atTop,
        eventMass (p j) (fun x=>eps < |(X j x : ℝ)/(N j : ℝ)-rho|)≤
          eventMass (p j) (fun x=>Nat.floor (upper*(N j : ℝ))<X j x) := by
      filter_upwards [hpos] with j hj
      apply eventMass_mono
      intro x hx
      have hy : 0≤(X j x : ℝ)/(N j : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      -- At rho=0 a lower deviation would require a nonnegative ratio < -eps.
      have he : eps<(X j x : ℝ)/(N j : ℝ) := by
        simpa only [hr0,sub_zero,abs_of_nonneg hy] using hx
      exact floor_lt_of_normalized_lt _ _ upper hj hu0.le (by rw [hr0] at hue; linarith)
    exact squeeze_zero' hnonneg hbound hup
  · have hrp : 0<rho := lt_of_le_of_ne hrho (Ne.symm hr0)
    let lower : ℝ := max (rho/2) (rho-eps/2)
    have hl0 : 0<lower := lt_of_lt_of_le (by linarith : (0 : ℝ)<rho/2) (le_max_left _ _)
    have hlr : lower<rho := max_lt (by linarith) (by linarith)
    have hlc : lower<cap := hlr.trans hcap
    have hleps : rho-eps<lower := by
      have h := le_max_right (rho/2) (rho-eps/2)
      dsimp [lower]
      linarith
    have hlo := hlower lower ⟨hl0,hlc⟩ hlr
    have hsum : Tendsto (fun j=>
        eventMass (p j) (fun x=>X j x≤Nat.floor (lower*(N j : ℝ)))+
        eventMass (p j) (fun x=>Nat.floor (upper*(N j : ℝ))<X j x))
        atTop (𝓝 0) := by simpa only [add_zero] using hlo.add hup
    have hbound : ∀ᶠj in atTop,
        eventMass (p j) (fun x=>eps < |(X j x : ℝ)/(N j : ℝ)-rho|)≤
          eventMass (p j) (fun x=>X j x≤Nat.floor (lower*(N j : ℝ)))+
          eventMass (p j) (fun x=>Nat.floor (upper*(N j : ℝ))<X j x) := by
      filter_upwards [hpos] with j hj
      apply le_trans (eventMass_mono (p j)
        (fun x=>eps < |(X j x : ℝ)/(N j : ℝ)-rho|)
        (fun x=>X j x≤Nat.floor (lower*(N j : ℝ)) ∨
          Nat.floor (upper*(N j : ℝ))<X j x) ?_) (eventMass_or_le _ _ _)
      intro x hx
      by_cases hy:(X j x : ℝ)/(N j : ℝ)<rho
      · left
        rw [abs_of_neg (sub_neg.mpr hy)] at hx
        exact normalized_le_implies_le_floor _ _ lower hj (by linarith)
      · right
        rw [abs_of_nonneg (by linarith : 0≤(X j x : ℝ)/(N j : ℝ)-rho)] at hx
        exact floor_lt_of_normalized_lt _ _ upper hj hu0.le (by linarith)
    exact squeeze_zero' hnonneg hbound hsum

end SixBirdsBH.Limits.OptimizedBudget
