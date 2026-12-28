import SixBirdsBH.Limits.OrderingProductLimit
import SixBirdsBH.Prediction.EntropyConditional.Island

/-! The uniform limit of the product ratio in the critical-step island
calculation. The identification of this ratio with the physical Clifford
source probability is a separate finite counting problem. -/
noncomputable section
open scoped BigOperators Topology
open Filter

namespace SixBirdsBH.Limits.IslandCriticalLimit
open SixBirdsBH.Limits.OrderingProductLimit

/-- The product over indices h+m+1 through 2h+m, with h factors. -/
def criticalDenominator (h m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range h, (1 - (4 : ℝ)⁻¹ ^ (h + m + i + 1))

def criticalSuccess (h m : ℕ) : ℝ := cProd (2*h) / criticalDenominator h m

theorem criticalDenominator_split (h m : ℕ) :
    aProd (2*h + m) = aProd (h + m) * criticalDenominator h m := by
  rw [show 2*h+m = (h+m)+h by omega]
  exact Finset.prod_range_add _ (h+m) h

private theorem criticalDenominator_le_one (h m : ℕ) : criticalDenominator h m ≤ 1 := by
  apply Finset.prod_le_one
  · intro i _
    exact sub_nonneg.mpr (pow_le_one₀ (by norm_num : 0 ≤ (4 : ℝ)⁻¹) (by norm_num))
  · intro i _
    exact sub_le_self _ (pow_nonneg (by norm_num) _)

private theorem aProd_antitone : Antitone aProd := by
  apply antitone_nat_of_succ_le
  intro n
  rw [aProd_succ]
  exact mul_le_of_le_one_right (aProd_pos n).le (sub_le_self _ (by positivity))

/-- Bounds independent of the effective reference width. -/
theorem criticalDenominator_bounds (h m : ℕ) :
    A / aProd h ≤ criticalDenominator h m ∧ criticalDenominator h m ≤ 1 := by
  refine ⟨(div_le_iff₀ (aProd_pos h)).mpr ?_, criticalDenominator_le_one h m⟩
  have hl := A_le_aProd (2*h+m)
  rw [criticalDenominator_split] at hl
  have hD : 0 ≤ criticalDenominator h m :=
    Finset.prod_nonneg (fun _ _ =>
      sub_nonneg.mpr (pow_le_one₀ (by norm_num : 0 ≤ (4 : ℝ)⁻¹) (by norm_num)))
  rw [mul_comm]
  exact hl.trans (mul_le_mul_of_nonneg_right (aProd_antitone (Nat.le_add_right h m)) hD)

theorem criticalSuccess_bounds (h m : ℕ) :
    C ≤ criticalSuccess h m ∧ criticalSuccess h m ≤ cProd (2*h) / (A / aProd h) := by
  obtain ⟨hl, hu⟩ := criticalDenominator_bounds h m
  have hpos := div_pos A_pos (aProd_pos h)
  have hD := hpos.trans_le hl
  unfold criticalSuccess
  refine ⟨(C_le_cProd (2*h)).trans ?_, div_le_div_of_nonneg_left (cProd_pos _).le hpos hl⟩
  simpa only [div_one] using div_le_div_of_nonneg_left (cProd_pos (2*h)).le hD hu

/-- One cutoff for all m, even when m varies arbitrarily with h. -/
theorem critical_error_uniform_limit :
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, ∀ h ≥ H, ∀ m : ℕ,
      |(1 - criticalSuccess h m) - (1 - C)| < ε := by
  have h2 : Tendsto (fun h : ℕ => 2*h) atTop atTop := by
    refine tendsto_atTop_mono (fun h => ?_) tendsto_id
    change h ≤ 2*h
    omega
  have hu : Tendsto (fun h : ℕ => cProd (2*h) / (A / aProd h)) atTop (𝓝 C) := by
    have hA : Tendsto (fun h : ℕ => A / aProd h) atTop (𝓝 (A/A)) :=
      tendsto_const_nhds.div aProd_tendsto A_pos.ne'
    rw [div_self A_pos.ne'] at hA
    simpa only [div_one] using (cProd_tendsto.comp h2).div hA one_ne_zero
  intro ε hε
  obtain ⟨H, hH⟩ := Metric.tendsto_atTop.mp hu ε hε
  refine ⟨H, fun h hh m => ?_⟩
  have he := hH h hh
  rw [Real.dist_eq, abs_lt] at he
  obtain ⟨hl, hu⟩ := criticalSuccess_bounds h m
  rw [abs_lt]
  constructor <;> linarith [he.2]

theorem critical_error_limit_pos : 0 < 1 - C := by
  have h := C_le_cProd 1
  rw [show cProd 1 = (1/2 : ℝ) by norm_num [cProd_succ]] at h
  linarith

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Information SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.FinalChannelSource SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Prediction.EntropyConditional
open SixBirdsBH.Singularity.Crowding (TV)

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin (n+1)}

set_option maxHeartbeats 2000000 in
/-- On the original Bell-reference source, with one retained schedule and a
fixed formation label, the weighted conditional TV error at the critical
step is the complement of the actual next-cut entropy success event. -/
theorem original_quantum_critical_error_eq (f : F → Bool) (h : ℕ)
    (t : EvaporationClock (n+1)) (ht : t.val < n+1)
    (hwidth : n+1 = 2*h + Fintype.card D)
    (hcut : (nextClock t).val = h + Fintype.card D) :
    let m := Fintype.card D
    let ρ := quantumScheduleInitial (D:=D) (Z:=Z) f
    (∑ s, (originalCurrentLaw (order:=order) ρ t).mass s *
      TV ((originalNextRow (order:=order) ρ t s).push (fun z => (nextClock t,z)))
        (islandKernel m (t,s))) =
    1 - eventMass (scheduleLaw (order:=order)) (fun x =>
      (sampledSchedule x.1 x.2).entropy ρ (nextClock t).val = (h + m : ℕ)) := by
  classical
  let ρ := quantumScheduleInitial (D:=D) (Z:=Z) f
  let m := Fintype.card D
  let μ := scheduleLaw (order:=order)
  let r := originalReadout (order:=order) ρ (nextClock t)
  let b := tropicalIndex (n+1) m (nextClock t)
  let E := fun x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order =>
    (sampledSchedule x.1 x.2).entropy ρ (nextClock t).val = (h + m : ℕ)
  have hweighted :
      (∑ s, (originalCurrentLaw (order:=order) ρ t).mass s *
        TV ((originalNextRow (order:=order) ρ t s).push (fun z => (nextClock t,z)))
          (islandKernel m (t,s))) = eventMass μ (fun x => r x ≠ b) := by
    calc
      _ = ∑ s, (originalCurrentLaw (order:=order) ρ t).mass s *
          TV (originalNextRow (order:=order) ρ t s) (FiniteLaw.point b) := by
        apply Finset.sum_congr rfl
        intro s _
        exact congrArg ((originalCurrentLaw (order:=order) ρ t).mass s * ·)
          (tagged_row_island_emission (order:=order) ρ m t s ht)
      _ = _ := (original_quantum_row_comparison (physicalOrder:=order) f t).1
  change _ = 1 - eventMass μ E
  rw [hweighted]
  have hm := mass_neq (μ.push r) b
  rw [eventMass_push] at hm
  rw [hm]
  congr 1
  have htarget : min (nextClock t).val (n+1-(nextClock t).val+m) = h+m := by
    change (nextClock t).val = h+m at hcut
    change n+1 = 2*h+m at hwidth
    omega
  have he x : r x = b ↔ E x := by
    have hne := index_mismatch_iff (sampledSchedule x.1 x.2) ρ
      (quantum_initial_prepared f) (nextClock t) m
    rw [htarget] at hne
    exact not_iff_not.mp hne
  change (∑ x, if r x = b then μ.mass x else 0) = _
  unfold eventMass
  exact Finset.sum_congr rfl (fun x _ => if_congr (he x) rfl rfl)

/-- The critical entropy event uses one uniform final physical channel on
the actual Bell-reference preparation. The retained path law pays this
replacement without any independence assumption between the two readings. -/
theorem original_quantum_critical_success_final_channel (f : F → Bool) (h : ℕ)
    (t : EvaporationClock (n+1)) :
    let m := Fintype.card D
    let ρ := quantumScheduleInitial (D:=D) (Z:=Z) f
    eventMass (scheduleLaw (order:=order)) (fun x =>
      (sampledSchedule x.1 x.2).entropy ρ t.val = (h + m : ℕ)) =
    eventMass (uniformChannelLaw (W:=ClassicalWires D F Z)) (fun C =>
      pathEntropy (finalPath (order:=order) C ρ) t = (h + m : ℕ)) := by
  classical
  let ρ := quantumScheduleInitial (D:=D) (Z:=Z) f
  let observe := fun path : Fin (n+2) → ℝ => decide (path t = (h + Fintype.card D : ℕ))
  have hl := original_entropy_path_law (order:=order) ρ observe
  have he := congrArg (fun law : FiniteLaw Bool => eventMass law (fun b => b = true)) hl
  simpa only [eventMass_push, observe, decide_eq_true_eq] using he

#print axioms criticalDenominator_split
#print axioms criticalDenominator_bounds
#print axioms criticalSuccess_bounds
#print axioms critical_error_uniform_limit
#print axioms critical_error_limit_pos
#print axioms original_quantum_critical_error_eq
#print axioms original_quantum_critical_success_final_channel

end SixBirdsBH.Limits.IslandCriticalLimit
