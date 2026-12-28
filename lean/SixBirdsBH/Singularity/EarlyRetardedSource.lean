import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.VecNotation

/-! On the early-retarded detector the two masks change the wave
operator on causally separated sets. Both slots of the old covariance
must be retained. The final cap agrees with the actual detector at a
finite, radius-dependent cutoff, so the stress bound has to be
independent of the number of caps. -/

open Filter Finset Topology

namespace SixBirdsBH.Singularity

/-- The four density wave operators in (2003) have the same forcing.
Once the opposite insertions vanish on each response, uniqueness for
the common advanced data yields the exact packet identity (2004). -/
theorem early_retarded_masked_packet {V F D : Type*}
    [AddCommGroup V] [AddCommGroup F] [AddCommGroup D]
    {base exterior core : V →+ F} {futureData : V →+ D}
    {w00 w10 w01 w11 : V} {test : F}
    (h00 : base w00 = test)
    (h10 : base w10 + exterior w10 = test)
    (h01 : base w01 + core w01 = test)
    (hCore : core (w10 - w00) = 0)
    (hExterior : exterior (w01 - w00) = 0)
    (hFuture00 : futureData w00 = 0) (hFuture10 : futureData w10 = 0)
    (hFuture01 : futureData w01 = 0)
    (hUnique : ∀ w, base w + exterior w + core w = test → futureData w = 0 → w = w11) :
    w11 = w00 + (w10 - w00) + (w01 - w00) := by
  symm
  apply hUnique
  · simp only [map_add, map_sub] at hCore hExterior ⊢
    rw [sub_eq_zero.mp hCore, sub_eq_zero.mp hExterior]
    calc
      _ = (base w10 + exterior w10) + (base w01 + core w01) - base w00 := by abel
      _ = test := by rw [h10, h01, h00]; abel
  · simp [hFuture00, hFuture10, hFuture01]

/-- The two ordered crossed pairings in (2005) survive on the same
old covariance, even when both wave-operator insertions separate. -/
theorem early_retarded_masked_covariance {V S : Type*}
    [AddCommGroup V] [AddCommGroup S] (covariance : V →+ V →+ S)
    (f g eF eG cF cG : V) :
    covariance (f + eF + cF) (g + eG + cG) - covariance (f + cF) (g + cG) =
      covariance (f + eF) (g + eG) - covariance f g +
        covariance eF cG + covariance cF eG := by
  simp only [map_add, AddMonoidHom.add_apply]
  abel

private theorem early_retarded_geometric_bound {q : ℝ} (hq : 0 ≤ q) (hqOne : q < 1)
    (n : ℕ) : (∑ j ∈ range n, q^j) ≤ (1-q)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hq hqOne]
  exact (summable_geometric_of_lt_one hq hqOne).sum_le_tsum (range n) (fun j _ => pow_nonneg hq j)

/-- The low-advance crossed terms grow from opposite ends of the
finite prefix. Above the split the remaining geometric price is
summed from the first high cap. The bound is uniform in both lengths. -/
theorem early_retarded_cap_telescope {cap : ℕ → ℝ} {pre post : ℕ} {a q : ℝ}
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hqOne : q < 1) (hBase : |cap 0| ≤ a)
    (hBefore : ∀ j < pre, |cap (j+1) - cap j| ≤ a * (q^j + q^(pre-1-j)))
    (hAfter : ∀ j < post, |cap (pre+j+1) - cap (pre+j)| ≤ a * q^j) :
    |cap (pre+post)| ≤ a + 3*a*(1-q)⁻¹ := by
  have hBeforeSum : (∑ j ∈ range pre, |cap (j+1) - cap j|) ≤ 2*a*(1-q)⁻¹ := by
    calc
      _ ≤ ∑ j ∈ range pre, a * (q^j + q^(pre-1-j)) :=
        sum_le_sum (fun j hj => hBefore j (mem_range.mp hj))
      _ = 2*a*(∑ j ∈ range pre, q^j) := by
        rw [← mul_sum, sum_add_distrib, sum_range_reflect (fun j : ℕ => q^j)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (early_retarded_geometric_bound hq hqOne pre) (by positivity)
  have hAfterSum : (∑ j ∈ range post, |cap (pre+j+1) - cap (pre+j)|) ≤ a*(1-q)⁻¹ := by
    calc
      _ ≤ ∑ j ∈ range post, a*q^j :=
        sum_le_sum (fun j hj => hAfter j (mem_range.mp hj))
      _ = a*(∑ j ∈ range post, q^j) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (early_retarded_geometric_bound hq hqOne post) ha
  have hTel (length : ℕ) : |cap length| ≤ |cap 0| + ∑ j ∈ range length, |cap (j+1)-cap j| := by
    induction length with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      have hStep := abs_add_le (cap j) (cap (j+1) - cap j)
      rw [add_sub_cancel] at hStep
      linarith
  have h := hTel (pre+post)
  rw [sum_range_add] at h
  linarith

/-- Normalized physical detector rows in (P10), in the order NN, KK
and mixed angular pressure. The stress and radius are physical. -/
noncomputable def earlyRetardedStress (hbar J radius k : ℝ) (stress : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ![radius^2 * stress 0 / (hbar * J),
    radius^(3+k) * stress 1 / hbar,
    radius^((5+k)/2) * stress 2 / (hbar * Real.sqrt J)]

/-- On every detector in the early gap, the last finite cap uses the
same metric, subtraction and two-slot readout as the actual history.
Under that identification and the three per-cap budgets, one cutoff
in the observing age pays all three physical stress prices. -/
theorem early_retarded_uniform_stress {C loss q : ℝ}
    (hC : 0 ≤ C) (hLoss : 0 < loss) (hq : 0 ≤ q) (hqOne : q < 1)
    {hbar epsilon mass k : ℝ} {band : ℝ → ℝ → Prop}
    {actual : ℝ → ℝ → Fin 3 → ℝ} {cap : ℝ → ℝ → ℕ → Fin 3 → ℝ}
    (hDetector : ∀ d ≥ 1, ∀ R, band d R → ∃ pre post : ℕ,
      (∀ i, cap d R (pre+post) i = actual d R i) ∧
      let a := C * d^(-loss)
      let readout := fun j => earlyRetardedStress hbar (epsilon*mass / d^2) R k (cap d R j)
      (∀ i, |readout 0 i| ≤ a) ∧
      (∀ j < pre, ∀ i, |readout (j+1) i - readout j i| ≤ a*(q^j + q^(pre-1-j))) ∧
      (∀ j < post, ∀ i, |readout (pre+j+1) i - readout (pre+j) i| ≤ a*q^j)) :
    ∀ tolerance > 0, ∀ᶠ d : ℝ in atTop, ∀ R, band d R → ∀ i,
      |earlyRetardedStress hbar (epsilon*mass / d^2) R k (actual d R) i| < tolerance := by
  intro tolerance htol
  have hDecay : Tendsto (fun d : ℝ => (1 + 3*(1-q)⁻¹)*C*d^(-loss)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hLoss).const_mul ((1 + 3*(1-q)⁻¹)*C)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hDecay.eventually (gt_mem_nhds htol)] with d hd hsmall
  intro R hR i
  obtain ⟨pre, post, hMatch, hBase, hBefore, hAfter⟩ := hDetector d hd R hR
  have hBound := early_retarded_cap_telescope (cap :=
    fun j => earlyRetardedStress hbar (epsilon*mass / d^2) R k (cap d R j) i)
    (pre := pre) (post := post)
    (a := C*d^(-loss)) (mul_nonneg hC (Real.rpow_nonneg (by linarith) _)) hq hqOne
    (hBase i) (fun j hj => hBefore j hj i) (fun j hj => hAfter j hj i)
  dsimp only at hBound
  rw [show cap d R (pre+post) = actual d R from funext hMatch] at hBound
  have hFactor : C*d^(-loss) + 3*(C*d^(-loss))*(1-q)⁻¹ =
      (1+3*(1-q)⁻¹)*C*d^(-loss) := by ring
  exact hBound.trans_lt (hFactor ▸ hsmall)

#print axioms early_retarded_masked_packet
#print axioms early_retarded_masked_covariance
#print axioms early_retarded_cap_telescope
#print axioms early_retarded_uniform_stress

end SixBirdsBH.Singularity
