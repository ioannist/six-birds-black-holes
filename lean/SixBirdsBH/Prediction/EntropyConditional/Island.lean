import SixBirdsBH.Prediction.EntropyConditional.Return

/-! UNCHECKED. Actual clock-only island target at emissions, plus exact
absorbing terminal rows and explicit critical-error/empty-grid controls. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Prediction.EntropyConditional
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Singularity.Crowding (TV)

theorem island_target_emission (N q : ℕ) (t : EvaporationClock N) (ht:t.val<N) :
    islandEntropy N q t=tropicalIndex N q (nextClock t) := by
  apply Fin.ext
  rw [island_emission_value t ht]
  simp only [tropicalIndex,nextClock_emission t ht]

theorem TV_tagged_point {Z : Type*} [Fintype Z] [DecidableEq Z]
    (p : FiniteLaw Z) (N : ℕ) (t : EvaporationClock N) (b : Z) :
    TV (p.push (fun z=>(t,z))) (FiniteLaw.point (t,b))=TV p (FiniteLaw.point b) := by
  rw [TV_point,TV_point]
  simp [FiniteLaw.push]

theorem tagged_row_island_emission {P E : Type*} [Fintype P] [DecidableEq P]
    [Fintype E] [DecidableEq E] {n : ℕ} {order : P≃Fin (n+1)}
    (ρ : Density (Basis P × Basis E)) (q : ℕ) (t : EvaporationClock (n+1))
    (s : EntropyGrid (n+1)) (ht:t.val<n+1) :
    TV ((originalNextRow (order:=order) ρ t s).push (fun z=>(nextClock t,z)))
      (islandKernel q (t,s))=
      TV (originalNextRow (order:=order) ρ t s) (FiniteLaw.point (tropicalIndex (n+1) q (nextClock t))) := by
  have hn:t≠terminalClock (n+1) := by
    intro h;have hh:=congrArg Fin.val h;simp only [terminalClock] at hh;omega
  simp only [islandKernel,islandNext,if_neg hn,island_target_emission _ _ t ht]
  exact TV_tagged_point _ _ _ _

theorem error_critical (N q : ℕ) (t : EvaporationClock N) (ht:2*t.val=N+q) :
    errorLevel N q t=1 := by simp [errorLevel,ht]

theorem error_off_critical (N q : ℕ) (t : EvaporationClock N) (ht:2*t.val≠N+q) :
    errorLevel N q t<1 := by
  apply pow_lt_one₀ (by norm_num) (by norm_num)
  intro h
  exact ht (Nat.eq_of_dist_eq_zero h)

theorem constant_next_row {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (μ : FiniteLaw X) (q : X→Y) (r : X→Z) (b : Z)
    (hr:∀x,r x=b) (y : Y) : trueRow μ q r y=FiniteLaw.point b := by
  apply FiniteLaw.ext
  intro z
  change (∑x,(μ.posterior q y).mass x*(FiniteLaw.point (r x)).mass z)=(FiniteLaw.point b).mass z
  simp_rw [hr]
  rw [←Finset.sum_mul,(μ.posterior q y).total,one_mul]

theorem push_constant {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq Z]
    (μ : FiniteLaw X) (r : X→Z) (b : Z) (hr:∀x,r x=b) : μ.push r=FiniteLaw.point b := by
  apply FiniteLaw.ext
  intro z
  change (∑x,if r x=z then μ.mass x else 0)=(if z=b then 1 else 0)
  simp_rw [hr]
  by_cases hz:b=z
  · subst z
    simpa only [if_pos rfl] using μ.total
  · simp [hz,Ne.symm hz]

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {physicalOrder : ClassicalWires D F Z≃Fin (n+1)}

theorem classical_terminal_index (S : LegalSchedule physicalOrder) (d : D→Bool) (f : F→Bool) :
    sourceIndex S (classicalScheduleInitial (Z:=Z) d f) (terminalClock (n+1))=0 := by
  unfold sourceIndex
  rw [show (terminalClock (n+1)).val=n+1 from rfl,classical_schedule_terminal]
  apply Fin.ext
  simpa only [Nat.cast_zero,Fin.val_zero] using entropyIndex_nat (n+1) 0 (by omega)

theorem quantum_terminal_index (S : LegalSchedule physicalOrder) (f : F→Bool) :
    sourceIndex S (quantumScheduleInitial (D:=D) (Z:=Z) f) (terminalClock (n+1))=
      entropyIndex (n+1) (Fintype.card D : ℝ) := by
  unfold sourceIndex
  rw [show (terminalClock (n+1)).val=n+1 from rfl,quantum_schedule_terminal]

theorem original_classical_terminal_row (d : D→Bool) (f : F→Bool) (s : EntropyGrid (n+1)) :
    originalNextRow (order:=physicalOrder) (classicalScheduleInitial (Z:=Z) d f) (terminalClock (n+1)) s=
      FiniteLaw.point 0 := by
  apply constant_next_row
  intro x
  simp only [originalReadout,nextClock_terminal,classical_terminal_index]

theorem original_quantum_terminal_row (f : F→Bool) (s : EntropyGrid (n+1)) :
    originalNextRow (order:=physicalOrder) (quantumScheduleInitial (D:=D) (Z:=Z) f) (terminalClock (n+1)) s=
      FiniteLaw.point (entropyIndex (n+1) (Fintype.card D : ℝ)) := by
  apply constant_next_row
  intro x
  simp only [originalReadout,nextClock_terminal,quantum_terminal_index]

theorem original_classical_terminal_current (d : D→Bool) (f : F→Bool) :
    originalCurrentLaw (order:=physicalOrder) (classicalScheduleInitial (Z:=Z) d f) (terminalClock (n+1))=
      FiniteLaw.point 0 := by
  apply push_constant
  intro x
  exact classical_terminal_index _ d f

theorem original_quantum_terminal_current (f : F→Bool) :
    originalCurrentLaw (order:=physicalOrder) (quantumScheduleInitial (D:=D) (Z:=Z) f) (terminalClock (n+1))=
      FiniteLaw.point (entropyIndex (n+1) (Fintype.card D : ℝ)) := by
  apply push_constant
  intro x
  exact quantum_terminal_index _ f

theorem original_classical_terminal_island (d : D→Bool) (f : F→Bool) (s : EntropyGrid (n+1))
    (hs:0<(originalCurrentLaw (order:=physicalOrder) (classicalScheduleInitial (Z:=Z) d f) (terminalClock (n+1))).mass s) :
    TV ((originalNextRow (order:=physicalOrder) (classicalScheduleInitial (Z:=Z) d f) (terminalClock (n+1)) s).push
      (fun z=>(nextClock (terminalClock (n+1)),z))) (islandKernel 0 (terminalClock (n+1),s))=0 := by
  have he:s=0 := by
    by_contra hn
    rw [original_classical_terminal_current] at hs
    simpa [FiniteLaw.point,hn] using hs
  subst s
  rw [nextClock_terminal,island_terminal,TV_tagged_point,original_classical_terminal_row,TV_point]
  simp [FiniteLaw.point]

theorem original_quantum_terminal_island (f : F→Bool) (s : EntropyGrid (n+1))
    (hs:0<(originalCurrentLaw (order:=physicalOrder) (quantumScheduleInitial (D:=D) (Z:=Z) f) (terminalClock (n+1))).mass s) :
    TV ((originalNextRow (order:=physicalOrder) (quantumScheduleInitial (D:=D) (Z:=Z) f) (terminalClock (n+1)) s).push
      (fun z=>(nextClock (terminalClock (n+1)),z))) (islandKernel (Fintype.card D) (terminalClock (n+1),s))=0 := by
  have he:s=entropyIndex (n+1) (Fintype.card D : ℝ) := by
    by_contra hn
    rw [original_quantum_terminal_current] at hs
    simpa [FiniteLaw.point,hn] using hs
  subst s
  rw [nextClock_terminal,island_terminal,TV_tagged_point,original_quantum_terminal_row,TV_point]
  simp [FiniteLaw.point]

theorem original_classical_typical_off_critical (d : D→Bool) (f : F→Bool)
    (t : EvaporationClock (n+1)) (ht:2*t.val≠n+1) :
    0<(originalCurrentLaw (order:=physicalOrder) (classicalScheduleInitial (Z:=Z) d f) t).mass
      (tropicalIndex (n+1) 0 t) ∧
    TV (originalNextRow (order:=physicalOrder) (classicalScheduleInitial (Z:=Z) d f) t (tropicalIndex (n+1) 0 t))
      (FiniteLaw.point (tropicalIndex (n+1) 0 (nextClock t)))≤
      min 1 (errorLevel (n+1) 0 (nextClock t)/(1-errorLevel (n+1) 0 t)) := by
  have he:errorLevel (n+1) 0 t<1 := error_off_critical _ _ t (by simpa using ht)
  exact (original_classical_row_comparison (physicalOrder:=physicalOrder) d f t).2.2.2.2.2 he

theorem original_quantum_typical_off_critical (f : F→Bool) (t : EvaporationClock (n+1))
    (ht:2*t.val≠n+1+Fintype.card D) :
    0<(originalCurrentLaw (order:=physicalOrder) (quantumScheduleInitial (D:=D) (Z:=Z) f) t).mass
      (tropicalIndex (n+1) (Fintype.card D) t) ∧
    TV (originalNextRow (order:=physicalOrder) (quantumScheduleInitial (D:=D) (Z:=Z) f) t (tropicalIndex (n+1) (Fintype.card D) t))
      (FiniteLaw.point (tropicalIndex (n+1) (Fintype.card D) (nextClock t)))≤
      min 1 (errorLevel (n+1) (Fintype.card D) (nextClock t)/(1-errorLevel (n+1) (Fintype.card D) t)) := by
  exact (original_quantum_row_comparison (physicalOrder:=physicalOrder) f t).2.2.2.2.2
    (error_off_critical _ _ t ht)

/-- The actual zero-wire entropy carrier has ONE point, and every law on it
is that point law. No nonempty physical draw or next emission is invented. -/
theorem zero_entropy_grid_law (p : FiniteLaw (EntropyGrid 0)) : p=FiniteLaw.point 0 := by
  apply FiniteLaw.ext
  intro z
  have hz:z=0 := by
    apply Fin.ext
    have := z.isLt
    change z.val=0
    omega
  subst z
  have h:=p.total
  change (∑x : Fin 1,p.mass x)=1 at h
  simpa only [Fin.sum_univ_one,FiniteLaw.point,if_pos rfl] using h

#print axioms island_target_emission
#print axioms TV_tagged_point
#print axioms tagged_row_island_emission
#print axioms error_critical
#print axioms error_off_critical
#print axioms constant_next_row
#print axioms push_constant
#print axioms classical_terminal_index
#print axioms quantum_terminal_index
#print axioms original_classical_terminal_row
#print axioms original_quantum_terminal_row
#print axioms original_classical_terminal_current
#print axioms original_quantum_terminal_current
#print axioms original_classical_terminal_island
#print axioms original_quantum_terminal_island
#print axioms original_classical_typical_off_critical
#print axioms original_quantum_typical_off_critical
#print axioms zero_entropy_grid_law
end SixBirdsBH.Prediction.EntropyConditional
