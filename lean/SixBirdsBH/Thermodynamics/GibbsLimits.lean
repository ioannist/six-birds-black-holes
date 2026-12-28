import SixBirdsBH.Thermodynamics.GibbsCore
import Mathlib.Order.Filter.AtTopBot.Field

/-! Version 02 imports the frozen actual Gibbs law from version 01.
It adds finite-gap applicability, limits, and constant/tied controls.
No Hawking-temperature or Schwarzschild calibration is asserted. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SixBirdsBH.Thermodynamics.GibbsLimits
open SixBirdsBH.Thermodynamics.GibbsCore

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]

theorem not_excited_iff (u : K → ℝ) :
    ¬(excited u).Nonempty ↔ ∀ i,u i=groundEnergy u := by
  constructor
  · intro h i
    by_contra hi
    exact h ⟨i,by simp [excited,hi]⟩
  · intro h ⟨i,hi⟩
    have hn : u i≠groundEnergy u := (Finset.mem_filter.mp hi).2
    exact hn (h i)

theorem excited_nonempty_iff_nonconstant (u : K → ℝ) :
    (excited u).Nonempty ↔ ∃ i j,u i≠u j := by
  constructor
  · rintro ⟨i,hi⟩
    have hn : u i≠groundEnergy u := (Finset.mem_filter.mp hi).2
    rcases ground_energy_attained u with ⟨j,hj⟩
    refine ⟨i,j,?_⟩
    simpa [hj] using hn
  · intro h
    by_contra he
    have hc := (not_excited_iff u).mp he
    rcases h with ⟨i,j,hij⟩
    exact hij ((hc i).trans (hc j).symm)

theorem meanCost_eq_of_constant (p : FiniteLaw K) (u : K → ℝ) (m : ℝ)
    (hu : ∀ i,u i=m) : meanCost p u=m := by
  unfold meanCost
  simp_rw [hu]
  rw [← Finset.sum_mul,p.total,one_mul]

theorem ground_energy_eq_of_le (u : K → ℝ) (m : ℝ) (hm : ∀ i,m≤u i)
    (hatt : ∃ i,u i=m) : groundEnergy u=m := by
  apply le_antisymm
  · rcases hatt with ⟨i,hi⟩
    simpa [hi] using ground_energy_le u i
  · exact Finset.le_inf' Finset.univ_nonempty u (fun i _ => hm i)

theorem exponential_gap_tendsto_zero (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun lam : ℝ => Real.exp (-lam*δ)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun lam : ℝ => lam*δ) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hδ).mpr tendsto_id
  simpa only [Function.comp_def,neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin

theorem meanCost_tendsto_ground_of_excited (u : K → ℝ) (h : (excited u).Nonempty) :
    Tendsto (fun lam : ℝ => meanCost (gibbs u lam) u) atTop (𝓝 (groundEnergy u)) := by
  have hrate : Tendsto (fun lam : ℝ =>
      (totalGap u (groundEnergy u)/(groundCount u (groundEnergy u) : ℝ))*
        Real.exp (-lam*finiteGap u h)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (exponential_gap_tendsto_zero _ (finite_gap_positive u h))
  have hlo : ∀ᶠ lam : ℝ in atTop,0≤meanCost (gibbs u lam) u-groundEnergy u := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    exact (actual_finite_gap_concentration u h lam hlam).1
  have hhi : ∀ᶠ lam : ℝ in atTop,meanCost (gibbs u lam) u-groundEnergy u≤
      (totalGap u (groundEnergy u)/(groundCount u (groundEnergy u) : ℝ))*
        Real.exp (-lam*finiteGap u h) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    exact (actual_finite_gap_concentration u h lam hlam).2
  have hgap := squeeze_zero' hlo hhi hrate
  simpa only [sub_add_cancel,zero_add] using
    hgap.add (tendsto_const_nhds : Tendsto (fun _ : ℝ => groundEnergy u) atTop (𝓝 (groundEnergy u)))

/-- The constant-energy branch is included; no artificial positive gap or
invertible price map is assigned to it. -/
theorem meanCost_tendsto_ground (u : K → ℝ) :
    Tendsto (fun lam : ℝ => meanCost (gibbs u lam) u) atTop (𝓝 (groundEnergy u)) := by
  by_cases h : (excited u).Nonempty
  · exact meanCost_tendsto_ground_of_excited u h
  · have hc := (not_excited_iff u).mp h
    have he : (fun lam : ℝ => meanCost (gibbs u lam) u)=(fun _ => groundEnergy u) :=
      funext (fun lam => meanCost_eq_of_constant (gibbs u lam) u _ hc)
    rw [he]
    exact tendsto_const_nhds

theorem shifted_weight_tendsto (u : K → ℝ) (i : K) :
    Tendsto (fun lam : ℝ => Real.exp (-lam*(u i-groundEnergy u))) atTop
      (𝓝 (if u i=groundEnergy u then 1 else 0)) := by
  by_cases hi : u i=groundEnergy u
  · simp only [hi,sub_self,mul_zero,Real.exp_zero,ite_true]
    exact tendsto_const_nhds
  · simp only [if_neg hi]
    exact exponential_gap_tendsto_zero _
      (sub_pos.mpr (lt_of_le_of_ne (ground_energy_le u i) (Ne.symm hi)))

theorem shifted_partition_tendsto_ground_count (u : K → ℝ) :
    Tendsto (fun lam : ℝ => partition (shifted u (groundEnergy u)) lam) atTop
      (𝓝 (groundCount u (groundEnergy u) : ℝ)) := by
  have h := tendsto_finset_sum Finset.univ (fun i _ => shifted_weight_tendsto u i)
  simpa [partition,shifted,groundCount,minimizers] using h

/-- Actual probabilities converge uniformly among tied ground states.
This is an entrywise limit on a finite carrier, not a supplied ground law. -/
theorem gibbs_mass_tendsto_ground (u : K → ℝ) (i : K) :
    Tendsto (fun lam : ℝ => (gibbs u lam).mass i) atTop
      (𝓝 (if u i=groundEnergy u then (groundCount u (groundEnergy u) : ℝ)⁻¹ else 0)) := by
  have hk : 0<(groundCount u (groundEnergy u) : ℝ) := by
    exact_mod_cast ground_count_positive u _ (ground_energy_attained u)
  have hformula (lam : ℝ) : (gibbs u lam).mass i =
      Real.exp (-lam*(u i-groundEnergy u))/partition (shifted u (groundEnergy u)) lam := by
    rw [gibbs_shift_mass u (groundEnergy u) lam]
    rfl
  simp_rw [hformula]
  have h := (shifted_weight_tendsto u i).div (shifted_partition_tendsto_ground_count u) (ne_of_gt hk)
  change Tendsto (fun lam : ℝ => Real.exp (-lam*(u i-groundEnergy u))/
    partition (shifted u (groundEnergy u)) lam) atTop
      (𝓝 ((if u i=groundEnergy u then (1 : ℝ) else 0)/(groundCount u (groundEnergy u) : ℝ))) at h
  by_cases hi : u i=groundEnergy u <;> simpa [hi,one_div] using h

theorem gibbs_mean_strictly_above_ground (u : K → ℝ) (h : (excited u).Nonempty) (lam : ℝ) :
    groundEnergy u<meanCost (gibbs u lam) u := by
  rcases h with ⟨i,hi⟩
  have hn : u i≠groundEnergy u := (Finset.mem_filter.mp hi).2
  have hgap : 0<u i-groundEnergy u :=
    sub_pos.mpr (lt_of_le_of_ne (ground_energy_le u i) (Ne.symm hn))
  have hterm : 0<Real.exp (-lam*(u i-groundEnergy u))*(u i-groundEnergy u) :=
    mul_pos (Real.exp_pos _) hgap
  have hsum : 0<∑ j,Real.exp (-lam*(u j-groundEnergy u))*(u j-groundEnergy u) :=
    lt_of_lt_of_le hterm (Finset.single_le_sum
      (f:=fun j => Real.exp (-lam*(u j-groundEnergy u))*(u j-groundEnergy u))
      (fun j _ => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (ground_energy_le u j)))
      (Finset.mem_univ i))
  have hc : 0<meanCost (gibbs u lam) u-groundEnergy u := by
    rw [centered_mean]
    exact div_pos hsum (partition_positive _ _)
  exact sub_pos.mp hc

theorem constant_cost_control (m lam : ℝ) :
    meanCost (gibbs (fun _ : Fin 3 => m) lam) (fun _ => m)=m :=
  meanCost_eq_of_constant _ _ _ (fun _ => rfl)

def tiedCost : Fin 3 → ℝ := ![0,0,1]

theorem tied_ground_energy : groundEnergy tiedCost=0 := by
  apply ground_energy_eq_of_le
  · intro i
    fin_cases i <;> norm_num [tiedCost]
  · exact ⟨0,rfl⟩

theorem tied_minimizers : minimizers tiedCost 0={0,1} := by
  ext i
  fin_cases i <;> norm_num [minimizers,tiedCost]

theorem tied_ground_count : groundCount tiedCost 0=2 := by
  rw [groundCount,tied_minimizers]
  decide

theorem tied_total_gap : totalGap tiedCost 0=1 := by
  norm_num [totalGap,tiedCost,Fin.sum_univ_succ]

/-- The factor 1/2 records both minimizers. Replacing their multiplicity by
one would discard a genuine improvement in the exact exponential bound. -/
theorem tied_ground_control (lam : ℝ) (hlam : 0≤lam) :
    0≤meanCost (gibbs tiedCost lam) tiedCost ∧
      meanCost (gibbs tiedCost lam) tiedCost≤(1/2 : ℝ)*Real.exp (-lam) := by
  have h := mean_gap_bound tiedCost 0 1 lam
    (by intro i; fin_cases i <;> norm_num [tiedCost]) ⟨0,rfl⟩
    (by intro i hi; fin_cases i <;> norm_num [tiedCost] at *) hlam
  simpa [tied_ground_count,tied_total_gap] using h

theorem tied_mass_limits :
    Tendsto (fun lam : ℝ => (gibbs tiedCost lam).mass 0) atTop (𝓝 (1/2 : ℝ)) ∧
    Tendsto (fun lam : ℝ => (gibbs tiedCost lam).mass 1) atTop (𝓝 (1/2 : ℝ)) ∧
    Tendsto (fun lam : ℝ => (gibbs tiedCost lam).mass 2) atTop (𝓝 (0 : ℝ)) := by
  constructor
  · have h := gibbs_mass_tendsto_ground tiedCost 0
    rw [tied_ground_energy,tied_ground_count] at h
    simpa [tiedCost] using h
  constructor
  · have h := gibbs_mass_tendsto_ground tiedCost 1
    rw [tied_ground_energy,tied_ground_count] at h
    simpa [tiedCost] using h
  · have h := gibbs_mass_tendsto_ground tiedCost 2
    rw [tied_ground_energy,tied_ground_count] at h
    simpa [tiedCost] using h

end SixBirdsBH.Thermodynamics.GibbsLimits
