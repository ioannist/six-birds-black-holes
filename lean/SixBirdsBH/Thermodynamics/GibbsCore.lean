import SixBirdsBH.Foundation.FiniteLaw
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! Actual normalized exponential laws and a quantitative finite-gap
concentration bound on an independently declared finite real cost array. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Thermodynamics.GibbsCore

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]

def partition (u : K → ℝ) (lam : ℝ) : ℝ := ∑ i, Real.exp (-lam*u i)

theorem partition_positive (u : K → ℝ) (lam : ℝ) : 0<partition u lam := by
  let i : K := Classical.choice inferInstance
  exact lt_of_lt_of_le (Real.exp_pos (-lam*u i))
    (Finset.single_le_sum (fun j _ => (Real.exp_pos (-lam*u j)).le) (Finset.mem_univ i))

def gibbs (u : K → ℝ) (lam : ℝ) : FiniteLaw K where
  mass i := Real.exp (-lam*u i)/partition u lam
  nonneg i := (div_pos (Real.exp_pos _) (partition_positive u lam)).le
  total := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (partition_positive u lam))

def meanCost (p : FiniteLaw K) (u : K → ℝ) : ℝ := ∑ i,p.mass i*u i
def shifted (u : K → ℝ) (m : ℝ) : K → ℝ := fun i => u i-m
def minimizers (u : K → ℝ) (m : ℝ) : Finset K := Finset.univ.filter (fun i => u i=m)
def groundCount (u : K → ℝ) (m : ℝ) : ℕ := (minimizers u m).card
def totalGap (u : K → ℝ) (m : ℝ) : ℝ := ∑ i : K, (u i-m)

theorem exponential_shift (u : K → ℝ) (m lam : ℝ) (i : K) :
    Real.exp (-lam*u i)=Real.exp (-lam*m)*Real.exp (-lam*(u i-m)) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem partition_shift (u : K → ℝ) (m lam : ℝ) :
    partition u lam=Real.exp (-lam*m)*partition (shifted u m) lam := by
  unfold partition shifted
  simp_rw [exponential_shift u m lam]
  rw [Finset.mul_sum]

theorem gibbs_shift_mass (u : K → ℝ) (m lam : ℝ) (i : K) :
    (gibbs u lam).mass i=(gibbs (shifted u m) lam).mass i := by
  change Real.exp (-lam*u i)/partition u lam =
    Real.exp (-lam*(u i-m))/partition (shifted u m) lam
  rw [partition_shift u m lam, exponential_shift u m lam i]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

theorem centered_mean (u : K → ℝ) (m lam : ℝ) :
    meanCost (gibbs u lam) u-m =
      (∑ i,Real.exp (-lam*(u i-m))*(u i-m))/partition (shifted u m) lam := by
  calc
    _ = ∑ i,(gibbs u lam).mass i*(u i-m) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (gibbs u lam).total,
        one_mul, meanCost]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [gibbs_shift_mass u m lam]
      change (Real.exp (-lam*(u i-m))/partition (shifted u m) lam)*(u i-m)=_
      ring

theorem ground_count_positive (u : K → ℝ) (m : ℝ) (hatt : ∃ i,u i=m) :
    0<groundCount u m := by
  rcases hatt with ⟨i,hi⟩
  exact Finset.card_pos.mpr ⟨i,by simp [minimizers,hi]⟩

theorem shifted_partition_ground_lower (u : K → ℝ) (m lam : ℝ) :
    (groundCount u m : ℝ)≤partition (shifted u m) lam := by
  have he (i : K) (hi : i∈minimizers u m) : Real.exp (-lam*(u i-m))=1 := by
    have hu : u i=m := (Finset.mem_filter.mp hi).2
    simp [hu]
  calc
    _ = ∑ i∈minimizers u m,(1 : ℝ) := by simp [groundCount]
    _ = ∑ i∈minimizers u m,Real.exp (-lam*(u i-m)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (he i hi).symm
    _ ≤ ∑ i,Real.exp (-lam*(u i-m)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => (Real.exp_pos _).le)
    _ = _ := rfl

/-- The substantive estimate comes directly from the actual exponential
weights. Minimum and gap hypotheses concern the cost array, not its Gibbs
mean or an assumed concentration conclusion. -/
theorem mean_gap_bound (u : K → ℝ) (m δ lam : ℝ)
    (hm : ∀ i,m≤u i) (hatt : ∃ i,u i=m)
    (hgap : ∀ i,u i≠m → δ≤u i-m) (hlam : 0≤lam) :
    0≤meanCost (gibbs u lam) u-m ∧
      meanCost (gibbs u lam) u-m≤
        (totalGap u m/(groundCount u m : ℝ))*Real.exp (-lam*δ) := by
  have hk : 0<(groundCount u m : ℝ) := by
    exact_mod_cast ground_count_positive u m hatt
  have hN : 0≤∑ i,Real.exp (-lam*(u i-m))*(u i-m) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hm i)))
  have hbound : (∑ i,Real.exp (-lam*(u i-m))*(u i-m))≤
      totalGap u m*Real.exp (-lam*δ) := by
    calc
      _ ≤ ∑ i,(u i-m)*Real.exp (-lam*δ) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : u i=m
        · simp [hi]
        · have he : Real.exp (-lam*(u i-m))≤Real.exp (-lam*δ) := by
            apply Real.exp_le_exp.mpr
            simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left (hgap i hi) hlam)
          simpa only [mul_comm] using mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (hm i))
      _ = _ := by simp only [totalGap, Finset.sum_mul]
  rw [centered_mean]
  refine ⟨div_nonneg hN (partition_positive _ _).le, ?_⟩
  calc
    _ ≤ (∑ i,Real.exp (-lam*(u i-m))*(u i-m))/(groundCount u m : ℝ) :=
      div_le_div_of_nonneg_left hN hk (shifted_partition_ground_lower u m lam)
    _ ≤ (totalGap u m*Real.exp (-lam*δ))/(groundCount u m : ℝ) :=
      div_le_div_of_nonneg_right hbound hk.le
    _ = _ := by ring

/-- The ground energy is computed from the cost array. -/
def groundEnergy (u : K → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty u

theorem ground_energy_le (u : K → ℝ) (i : K) : groundEnergy u≤u i :=
  Finset.inf'_le u (Finset.mem_univ i)

theorem ground_energy_attained (u : K → ℝ) : ∃ i,u i=groundEnergy u := by
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty u with ⟨i,_,hi⟩
  exact ⟨i,hi.symm⟩

def excited (u : K → ℝ) : Finset K :=
  Finset.univ.filter (fun i => u i≠groundEnergy u)

def finiteGap (u : K → ℝ) (h : (excited u).Nonempty) : ℝ :=
  (excited u).inf' h (fun i => u i-groundEnergy u)

theorem finite_gap_positive (u : K → ℝ) (h : (excited u).Nonempty) : 0<finiteGap u h := by
  apply (Finset.lt_inf'_iff h).mpr
  intro i hi
  have hn : u i≠groundEnergy u := (Finset.mem_filter.mp hi).2
  exact sub_pos.mpr (lt_of_le_of_ne (ground_energy_le u i) (Ne.symm hn))

theorem finite_gap_le (u : K → ℝ) (h : (excited u).Nonempty) (i : K)
    (hi : u i≠groundEnergy u) : finiteGap u h≤u i-groundEnergy u :=
  Finset.inf'_le _ (by simp [excited,hi])

theorem actual_finite_gap_concentration (u : K → ℝ) (h : (excited u).Nonempty)
    (lam : ℝ) (hlam : 0≤lam) :
    0≤meanCost (gibbs u lam) u-groundEnergy u ∧
      meanCost (gibbs u lam) u-groundEnergy u≤
        (totalGap u (groundEnergy u)/(groundCount u (groundEnergy u) : ℝ))*
          Real.exp (-lam*finiteGap u h) :=
  mean_gap_bound u (groundEnergy u) (finiteGap u h) lam (ground_energy_le u)
    (ground_energy_attained u) (finite_gap_le u h) hlam

end SixBirdsBH.Thermodynamics.GibbsCore
