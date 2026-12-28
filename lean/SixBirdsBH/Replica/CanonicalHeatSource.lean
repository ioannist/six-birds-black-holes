import SixBirdsBH.Replica.SynchronizedReplicaTrace
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The two canonical heat branches use the same three-colour Wick
source, with their original incidence weights and edge units. -/
noncomputable section
open Finset Filter
open scoped BigOperators Topology

namespace SixBirdsBH.Replica

def canonicalHeatQ (lam : ℝ) : ℝ := Real.exp (-lam)

/-- The first two colours are the physical banks, and colour two is
the shared interaction. Two interaction chords meet in both banks. -/
def canonicalHeatCrossing (lam d : ℝ) (i j : Fin 3) : ℝ :=
  if i=2 then
    if j=2 then (canonicalHeatQ lam)^(2*d^2) else (canonicalHeatQ lam)^d
  else if j=2 then (canonicalHeatQ lam)^d
  else if i=j then canonicalHeatQ lam else 1

theorem canonical_heat_crossing_symm (lam d : ℝ) (i j : Fin 3) :
    canonicalHeatCrossing lam d i j = canonicalHeatCrossing lam d j i := by
  by_cases hi : i=2 <;> by_cases hj : j=2 <;> simp [canonicalHeatCrossing,hi,hj,eq_comm]

theorem canonical_heat_crossing_range (lam d : ℝ) (hlam : 0 < lam) (hd : 0 ≤ d) (i j : Fin 3) :
    canonicalHeatCrossing lam d i j ∈ Set.Icc (0 : ℝ) 1 := by
  have hq : canonicalHeatQ lam ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
  have hr (m : ℝ) (hm : 0 ≤ m) : (canonicalHeatQ lam)^m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hq.1 _,Real.rpow_le_one hq.1 hq.2 hm⟩
  unfold canonicalHeatCrossing
  split_ifs
  · exact hr _ (by positivity)
  · exact hr _ hd
  · exact hr _ hd
  · exact hq
  · exact ⟨zero_le_one,le_rfl⟩

def canonicalHeatTrace (lam d : ℝ) : SynchronizedAlgebra 3 →ₗ[ℝ] ℝ :=
  synchronizedTrace (canonicalHeatCrossing lam d)

theorem canonical_heat_trace_positive_cyclic (lam d : ℝ) (hlam : 0 < lam) (hd : 0 ≤ d) :
    (canonicalHeatTrace lam d) 1 = 1 ∧
    (∀ p, 0 ≤ canonicalHeatTrace lam d (star p*p)) ∧
    ∀ p q, canonicalHeatTrace lam d (p*q) = canonicalHeatTrace lam d (q*p) :=
  ⟨synchronized_trace_one _,
    synchronized_trace_positive _ (canonical_heat_crossing_range lam d hlam hd) (canonical_heat_crossing_symm lam d),
    synchronized_trace_cyclic _ (canonical_heat_crossing_range lam d hlam hd) (canonical_heat_crossing_symm lam d)⟩

def canonicalHeatPochhammer (lam : ℝ) : ℝ :=
  ∏' n : ℕ, (1-(canonicalHeatQ lam)^(n+1))

theorem canonical_heat_pochhammer_range (lam : ℝ) (hlam : 0 < lam) :
    canonicalHeatPochhammer lam ∈ Set.Ioc (0 : ℝ) 1 := by
  let q := canonicalHeatQ lam
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : Summable (fun n : ℕ => -(q^(n+1))) := by
    simpa [pow_succ] using ((summable_geometric_of_lt_one hq₀.le hq₁).mul_right q).neg
  have hp (n : ℕ) : 0 < 1-q^(n+1) := by
    have hh := pow_lt_one₀ hq₀.le hq₁ (by omega : n+1 ≠ 0)
    linarith
  have hl : Summable (fun n : ℕ => Real.log (1-q^(n+1))) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs
  change (∏' n : ℕ, (1-q^(n+1))) ∈ Set.Ioc (0 : ℝ) 1
  constructor
  · rw [← Real.rexp_tsum_eq_tprod hp hl]
    exact Real.exp_pos _
  · rw [← Real.rexp_tsum_eq_tprod hp hl,Real.exp_le_one_iff]
    exact tsum_nonpos fun n => Real.log_nonpos (hp n).le (sub_le_self _ (pow_nonneg hq₀.le _))

/-- The probability-to-edge conversion for one physical bank. -/
def canonicalHeatEdgeFactor (lam : ℝ) : ℝ :=
  lam*(canonicalHeatPochhammer lam)^3*(1-canonicalHeatQ lam)^2

theorem canonical_heat_edge_factor_range (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) :
    canonicalHeatEdgeFactor lam ∈ Set.Ioc (0 : ℝ) 1 := by
  have hP := canonical_heat_pochhammer_range lam hlam
  have hq₀ : 0 < canonicalHeatQ lam := Real.exp_pos _
  have hq₁ : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq : 0 < 1-canonicalHeatQ lam := by linarith
  constructor
  · unfold canonicalHeatEdgeFactor
    have hp := hP.1
    positivity
  · unfold canonicalHeatEdgeFactor
    exact mul_le_one₀ (mul_le_one₀ hlam₁ (pow_nonneg hP.1.le _) (pow_le_one₀ hP.1.le hP.2))
      (pow_nonneg hq.le _)
      (pow_le_one₀ hq.le (by linarith))

def canonicalHeatInteractionScale (lam d : ℝ) : ℝ :=
  (lam*(1-canonicalHeatQ lam)^(2*d-1))⁻¹

theorem canonical_mass_two_scale_lower (lam : ℝ) (hlam : 0 < lam) :
    (lam^4)⁻¹ ≤ canonicalHeatInteractionScale lam 2 := by
  have hq : 0 < 1-canonicalHeatQ lam := by
    have := Real.exp_lt_one_iff.mpr (show -lam < 0 by linarith)
    unfold canonicalHeatQ
    linarith
  have hqlam : 1-canonicalHeatQ lam ≤ lam := by
    have h := Real.add_one_le_exp (-lam)
    unfold canonicalHeatQ
    linarith
  have hpow : (1-canonicalHeatQ lam)^(2*(2 : ℝ)-1) = (1-canonicalHeatQ lam)^3 := by
    rw [show 2*(2 : ℝ)-1 = (3 : ℕ) by norm_num,Real.rpow_natCast]
  rw [canonicalHeatInteractionScale,hpow]
  apply inv_anti₀ (by positivity)
  calc
    lam*(1-canonicalHeatQ lam)^3 ≤ lam*lam^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hqlam _) hlam.le
    _ = _ := by ring

theorem canonical_half_scale (lam : ℝ) :
    canonicalHeatInteractionScale lam (1/2) = lam⁻¹ := by
  norm_num [canonicalHeatInteractionScale]

#print axioms canonical_heat_trace_positive_cyclic
#print axioms canonical_heat_pochhammer_range
#print axioms canonical_heat_edge_factor_range
#print axioms canonical_mass_two_scale_lower
#print axioms canonical_half_scale

end SixBirdsBH.Replica
