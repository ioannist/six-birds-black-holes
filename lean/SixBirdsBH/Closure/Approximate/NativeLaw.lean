import SixBirdsBH.Limits.Hiddenness.NativeBinReturn
import SixBirdsBH.Prediction.EntropyConditional.Island
import SixBirdsBH.Prediction.GridEnsemble
import SixBirdsBH.Information.PointMismatch
import SixBirdsBH.Limits.EarlyClassical.Return

/-! Actual retained native history / nearest-up source law.
No Clifford LegalSchedule is used. The only source event hypothesis is a
RAW entropy-deficit bound, whose actual probability is supplied separately.
The literal island candidate uses the SAME current marginal; null and
terminal rows keep the original conditional-law conventions. -/
noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Closure.Approximate.NativeLaw
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
  SixBirdsBH.Information SixBirdsBH.Prediction.EntropyConditional
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeSaturationTime
open SixBirdsBH.Limits.NativeRoundedSaturation
open SixBirdsBH.Limits.Hiddenness
open SixBirdsBH.Limits.Hiddenness.NativeBinReturn
open SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Singularity.Crowding (TV TV_nonneg)

attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000

abbrev Physical (Z : Type*) := ClassicalWires (Fin 1) (Fin 0) Z
variable {Z : Type*} [Fintype Z] [DecidableEq Z] {n L : ℕ}
local instance : Nonempty (Physical Z) := ⟨.inl 0⟩

/-- Exactly one retained initial word and zero late suffix depths. -/
abbrev History (ord : Physical Z ≃ Fin (n+1)) (len : ℕ) :=
  NativeHistory ord len (fun _=>0)
abbrev CCatalog := NativeRows.ClassicalCatalog (Fin 1) (Fin 0)
abbrev QCatalog := Fin 0 → Bool
abbrev ClassicalHost (ord : Physical Z ≃ Fin (n+1)) (len : ℕ) :=
  EvaporationClock (n+1) × (History ord len × CCatalog)
abbrev QuantumHost (ord : Physical Z ≃ Fin (n+1)) (len : ℕ) :=
  EvaporationClock (n+1) × (History ord len × QCatalog)

variable (order : Physical Z ≃ Fin (n+1))

theorem actual_empty_suffix (x : History order L) (c : Fin n) :
    (nativeSampledSchedule order x).suffix c=[] := by
  simp [nativeSampledSchedule]

theorem history_retained_classical (h : ClassicalHost order L) :
    (scheduleMicroNext h).2.1=h.2.1 := rfl
theorem history_retained_quantum (h : QuantumHost order L) :
    (scheduleMicroNext h).2.1=h.2.1 := rfl

/-- Arithmetic identification of j=1's original finite alphabet, no new quantizer. -/
def indexOne {N : ℕ} (q : Fin (N*1+1)) : EntropyGrid N :=
  ⟨q.val,by simpa using q.isLt⟩

def classicalIndex (x : History order L) (c : EvaporationClock (n+1))
    (l : CCatalog) : EntropyGrid (n+1) :=
  indexOne (NativeRows.classicalIndex 1 (by decide) order x c l)
def quantumIndex (x : History order L) (c : EvaporationClock (n+1))
    (f : QCatalog) : EntropyGrid (n+1) :=
  indexOne (NativeRows.quantumIndex 1 (by decide) order x c f)

def classicalObservation (h : ClassicalHost order L) : GridState (n+1) :=
  (h.1,classicalIndex order h.2.1 h.1 h.2.2)
def quantumObservation (h : QuantumHost order L) : GridState (n+1) :=
  (h.1,quantumIndex order h.2.1 h.1 h.2.2)

/-- Literal NativeRows readout; the only extra map is Fin(N*1+1) -> Fin(N+1). -/
theorem classical_observation_native (h : ClassicalHost order L) :
    classicalObservation order h =
      ((NativeRows.classicalLens 1 (by decide) order h.2.1 (h.1,h.2.2)).1,
        indexOne (NativeRows.classicalLens 1 (by decide) order h.2.1 (h.1,h.2.2)).2) := rfl
theorem quantum_observation_native (h : QuantumHost order L) :
    quantumObservation order h =
      ((NativeRows.quantumLens 1 (by decide) order h.2.1 (h.1,h.2.2)).1,
        indexOne (NativeRows.quantumLens 1 (by decide) order h.2.1 (h.1,h.2.2)).2) := rfl

theorem classical_observation_clock (h : ClassicalHost order L) :
    (classicalObservation order h).1=h.1 := rfl
theorem quantum_observation_clock (h : QuantumHost order L) :
    (quantumObservation order h).1=h.1 := rfl

/-- Quarter-bit deficit implies the actual nearest-up bin. The upper ceiling
is EARNED by NativeBinReturn from the original pure reference-bearing source. -/
theorem classical_quarter_bin (x : History order L) (c : EvaporationClock (n+1))
    (l : CCatalog)
    (hgap : (tropicalCeiling (n+1) 0 c.val : ℝ)-
      nativeEntropy order x (classicalScheduleInitial (Z:=Z) l.1 l.2).marginalRight c.val<1/4) :
    classicalIndex order x c l=tropicalIndex (n+1) 0 c := by
  have hlo : (tropicalCeiling (n+1) (Fintype.card (Fin 0)) c.val : ℝ)-binMargin 1 ≤
      nativeEntropy order x (classicalScheduleInitial (Z:=Z) l.1 l.2).marginalRight c.val := by
    norm_num only [Fintype.card_fin,binMargin,Nat.cast_one,mul_one]
    linarith
  have hi := (native_index_eq_entropy_iff 1 (by decide) order x
    (classicalScheduleInitial (Z:=Z) l.1 l.2) (classicalScheduleInitial_pure l.1 l.2) c).mpr hlo
  apply Fin.ext
  simpa only [classicalIndex,indexOne,NativeRows.classicalIndex,tropicalBin,tropicalIndex,
    tropicalCeiling,Fintype.card_fin,Nat.mul_one] using congrArg Fin.val hi

theorem quantum_quarter_bin (x : History order L) (c : EvaporationClock (n+1))
    (f : QCatalog)
    (hgap : (tropicalCeiling (n+1) 1 c.val : ℝ)-
      nativeEntropy order x (quantumScheduleInitial (D:=Fin 1) (Z:=Z) f).marginalRight c.val<1/4) :
    quantumIndex order x c f=tropicalIndex (n+1) 1 c := by
  have hlo : (tropicalCeiling (n+1) (Fintype.card (Fin 1)) c.val : ℝ)-binMargin 1 ≤
      nativeEntropy order x (quantumScheduleInitial (D:=Fin 1) (Z:=Z) f).marginalRight c.val := by
    norm_num only [Fintype.card_fin,binMargin,Nat.cast_one,mul_one]
    linarith
  have hi := (native_index_eq_entropy_iff 1 (by decide) order x
    (quantumScheduleInitial (D:=Fin 1) (Z:=Z) f) (quantumScheduleInitial_pure f) c).mpr hlo
  apply Fin.ext
  simpa only [quantumIndex,indexOne,NativeRows.quantumIndex,tropicalBin,tropicalIndex,
    tropicalCeiling,Fintype.card_fin,Nat.mul_one] using congrArg Fin.val hi

def ClassicalGood (W : Finset (EvaporationClock (n+1))) (x : History order L) : Prop :=
  ∀ c, c∉W → ∀ l : CCatalog,
    (tropicalCeiling (n+1) 0 c.val : ℝ)-
      nativeEntropy order x (classicalScheduleInitial (Z:=Z) l.1 l.2).marginalRight c.val<1/4
def QuantumGood (W : Finset (EvaporationClock (n+1))) (x : History order L) : Prop :=
  ∀ c, c∉W → ∀ f : QCatalog,
    (tropicalCeiling (n+1) 1 c.val : ℝ)-
      nativeEntropy order x (quantumScheduleInitial (D:=Fin 1) (Z:=Z) f).marginalRight c.val<1/4

private theorem island_next_active {N : ℕ} (m : ℕ) (c : EvaporationClock N)
    (s : EntropyGrid N) (hc : c.val<N) :
    islandNext m (c,s)=(nextClock c,tropicalIndex N m (nextClock c)) := by
  have hn : c≠terminalClock N := by
    intro h
    have hh := congrArg Fin.val h
    dsimp [terminalClock] at hh
    omega
  simp only [islandNext,if_neg hn,island_target_emission N m c hc]

theorem classical_terminal_match (p : History order L × CCatalog) :
    classicalObservation order (scheduleMicroNext (terminalClock (n+1),p))=
      islandNext 0 (classicalObservation order (terminalClock (n+1),p)) := by
  rw [scheduleMicroNext_terminal]
  simp [islandNext,classical_observation_clock]
theorem quantum_terminal_match (p : History order L × QCatalog) :
    quantumObservation order (scheduleMicroNext (terminalClock (n+1),p))=
      islandNext 1 (quantumObservation order (terminalClock (n+1),p)) := by
  rw [scheduleMicroNext_terminal]
  simp [islandNext,quantum_observation_clock]

theorem classical_next_correct (W : Finset (EvaporationClock (n+1)))
    (h : ClassicalHost order L) (hg : ClassicalGood order W h.2.1)
    (hw : nextClock h.1∉W) :
    classicalObservation order (scheduleMicroNext h)=islandNext 0 (classicalObservation order h) := by
  rcases h with ⟨c,x,l⟩
  by_cases hc : c=terminalClock (n+1)
  · subst c
    exact classical_terminal_match order (x,l)
  · have ht : c.val<n+1 := by
      have hb := c.isLt
      have hn : c.val≠n+1 := fun he=>hc (Fin.ext he)
      omega
    change (nextClock c,classicalIndex order x (nextClock c) l)=
      islandNext 0 (c,classicalIndex order x c l)
    rw [island_next_active 0 c _ ht,classical_quarter_bin order x (nextClock c) l (hg _ hw l)]

theorem quantum_next_correct (W : Finset (EvaporationClock (n+1)))
    (h : QuantumHost order L) (hg : QuantumGood order W h.2.1)
    (hw : nextClock h.1∉W) :
    quantumObservation order (scheduleMicroNext h)=islandNext 1 (quantumObservation order h) := by
  rcases h with ⟨c,x,f⟩
  by_cases hc : c=terminalClock (n+1)
  · subst c
    exact quantum_terminal_match order (x,f)
  · have ht : c.val<n+1 := by
      have hb := c.isLt
      have hn : c.val≠n+1 := fun he=>hc (Fin.ext he)
      omega
    change (nextClock c,quantumIndex order x (nextClock c) f)=
      islandNext 1 (c,quantumIndex order x c f)
    rw [island_next_active 1 c _ ht,quantum_quarter_bin order x (nextClock c) f (hg _ hw f)]

/-- The exceptional transition window is the PREIMAGE under nextClock. -/
def shifted (W : Finset (EvaporationClock (n+1))) : Finset (EvaporationClock (n+1)) :=
  Finset.univ.filter (fun c=>nextClock c∈W)

theorem classical_mismatch_only_shifted (W : Finset (EvaporationClock (n+1)))
    (h : ClassicalHost order L) (hg : ClassicalGood order W h.2.1)
    (hm : classicalObservation order (scheduleMicroNext h)≠islandNext 0 (classicalObservation order h)) :
    h.1∈shifted W := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  by_contra hw
  exact hm (classical_next_correct order W h hg hw)
theorem quantum_mismatch_only_shifted (W : Finset (EvaporationClock (n+1)))
    (h : QuantumHost order L) (hg : QuantumGood order W h.2.1)
    (hm : quantumObservation order (scheduleMicroNext h)≠islandNext 1 (quantumObservation order h)) :
    h.1∈shifted W := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  by_contra hw
  exact hm (quantum_next_correct order W h hg hw)

/- Only the needed finite algebra is shared privately. The public objects
below are the actual native observations, not a law-closeness assumption. -/
private def candidateFor {X : Type*} [Fintype X] {N : ℕ}
    (mu : FiniteLaw X) (obs : X→GridState N) (m : ℕ) :=
  (mu.push obs).push (fun y=>(y,islandNext m y))

private theorem candidateFor_mass {X : Type*} [Fintype X] {N : ℕ}
    (mu : FiniteLaw X) (obs : X→GridState N) (m : ℕ) (y z : GridState N) :
    (candidateFor mu obs m).mass (y,z)=
      (mu.push obs).mass y * (islandKernel m y).mass z := by
  change (∑ u,if (u,islandNext m u)=(y,z) then (mu.push obs).mass u else 0)=_
  calc
    _=(if (y,islandNext m y)=(y,z) then (mu.push obs).mass y else 0) := by
      apply Finset.sum_eq_single y
      · intro u _ hu
        simp [Prod.mk.injEq,hu]
      · simp
    _=_ := by
      by_cases hz : z=islandNext m y <;>
        simp [Prod.mk.injEq,islandKernel,FiniteLaw.point,hz,eq_comm]

private theorem weighted_joint_identity {X : Type*} [Fintype X] {N : ℕ}
    (mu : FiniteLaw X) (obs future : X→GridState N) (m : ℕ) :
    (∑ y,(mu.push obs).mass y * TV (trueRow mu obs future y) (islandKernel m y))=
      TV (trueJoint mu obs future) (candidateFor mu obs m) := by
  calc
    _=(∑ y : GridState N,∑ z : GridState N,
      (mu.push obs).mass y * |(trueRow mu obs future y).mass z-(islandKernel m y).mass z|)/2 := by
        simp only [TV,mul_div_assoc,Finset.sum_div,Finset.mul_sum]
    _=_ := by
      unfold TV
      conv_rhs => rw [Fintype.sum_prod_type]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      rw [actual_joint_disintegration,candidateFor_mass]
      rw [← mul_sub,abs_mul,abs_of_nonneg ((mu.push obs).nonneg y)]

private theorem weighted_mismatch_identity {X : Type*} [Fintype X] {N : ℕ}
    (mu : FiniteLaw X) (obs future : X→GridState N) (m : ℕ) :
    (∑ y,(mu.push obs).mass y * TV (trueRow mu obs future y) (islandKernel m y))=
      eventMass mu (fun x=>future x≠islandNext m (obs x)) := by
  calc
    _=mismatchProbability (mu.push obs)
      (mu.conditional obs (fun x=>FiniteLaw.point (future x))) (islandNext m) := by
        simp only [islandKernel,TV_point,trueRow,mismatchProbability]
    _=mismatchProbability mu (fun x=>FiniteLaw.point (future x)) (islandNext m ∘ obs) :=
      conditional_mismatchProbability mu obs _ _
    _=∑ x,if future x=islandNext m (obs x) then 0 else mu.mass x :=
      point_mismatch_sum mu future _
    _=_ := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : future x=islandNext m (obs x) <;> simp [h]

def classicalRow (mu : FiniteLaw (ClassicalHost order L)) :=
  trueRow mu (classicalObservation order) (fun h=>classicalObservation order (scheduleMicroNext h))
def quantumRow (mu : FiniteLaw (QuantumHost order L)) :=
  trueRow mu (quantumObservation order) (fun h=>quantumObservation order (scheduleMicroNext h))
def classicalJoint (mu : FiniteLaw (ClassicalHost order L)) :=
  trueJoint mu (classicalObservation order) (fun h=>classicalObservation order (scheduleMicroNext h))
def quantumJoint (mu : FiniteLaw (QuantumHost order L)) :=
  trueJoint mu (quantumObservation order) (fun h=>quantumObservation order (scheduleMicroNext h))
def classicalCandidate (mu : FiniteLaw (ClassicalHost order L)) :=
  candidateFor mu (classicalObservation order) 0
def quantumCandidate (mu : FiniteLaw (QuantumHost order L)) :=
  candidateFor mu (quantumObservation order) 1
def classicalWeightedTV (mu : FiniteLaw (ClassicalHost order L)) : ℝ :=
  ∑ y,(mu.push (classicalObservation order)).mass y * TV (classicalRow order mu y) (islandKernel 0 y)
def quantumWeightedTV (mu : FiniteLaw (QuantumHost order L)) : ℝ :=
  ∑ y,(mu.push (quantumObservation order)).mass y * TV (quantumRow order mu y) (islandKernel 1 y)

theorem classical_candidate_mass (mu : FiniteLaw (ClassicalHost order L)) (y z : GridState (n+1)) :
    (classicalCandidate order mu).mass (y,z)=
      (mu.push (classicalObservation order)).mass y*(islandKernel 0 y).mass z :=
  candidateFor_mass mu _ 0 y z
theorem quantum_candidate_mass (mu : FiniteLaw (QuantumHost order L)) (y z : GridState (n+1)) :
    (quantumCandidate order mu).mass (y,z)=
      (mu.push (quantumObservation order)).mass y*(islandKernel 1 y).mass z :=
  candidateFor_mass mu _ 1 y z

theorem classical_joint_disintegration (mu : FiniteLaw (ClassicalHost order L))
    (y z : GridState (n+1)) :
    (classicalJoint order mu).mass (y,z)=
      (mu.push (classicalObservation order)).mass y*(classicalRow order mu y).mass z :=
  actual_joint_disintegration mu _ _ y z
theorem quantum_joint_disintegration (mu : FiniteLaw (QuantumHost order L))
    (y z : GridState (n+1)) :
    (quantumJoint order mu).mass (y,z)=
      (mu.push (quantumObservation order)).mass y*(quantumRow order mu y).mass z :=
  actual_joint_disintegration mu _ _ y z

theorem classical_weighted_eq_jointTV (mu : FiniteLaw (ClassicalHost order L)) :
    classicalWeightedTV order mu=TV (classicalJoint order mu) (classicalCandidate order mu) :=
  weighted_joint_identity mu _ _ 0
theorem quantum_weighted_eq_jointTV (mu : FiniteLaw (QuantumHost order L)) :
    quantumWeightedTV order mu=TV (quantumJoint order mu) (quantumCandidate order mu) :=
  weighted_joint_identity mu _ _ 1

theorem classical_weighted_eq_mismatch (mu : FiniteLaw (ClassicalHost order L)) :
    classicalWeightedTV order mu=eventMass mu (fun h=>
      classicalObservation order (scheduleMicroNext h)≠islandNext 0 (classicalObservation order h)) :=
  weighted_mismatch_identity mu _ _ 0
theorem quantum_weighted_eq_mismatch (mu : FiniteLaw (QuantumHost order L)) :
    quantumWeightedTV order mu=eventMass mu (fun h=>
      quantumObservation order (scheduleMicroNext h)≠islandNext 1 (quantumObservation order h)) :=
  weighted_mismatch_identity mu _ _ 1

theorem classical_null_row (mu : FiniteLaw (ClassicalHost order L)) (y : GridState (n+1))
    (hy : (mu.push (classicalObservation order)).mass y=0) :
    classicalRow order mu y=mu.mixture (fun h=>FiniteLaw.point
      (classicalObservation order (scheduleMicroNext h))) :=
  true_row_unsupported mu _ _ y hy
theorem quantum_null_row (mu : FiniteLaw (QuantumHost order L)) (y : GridState (n+1))
    (hy : (mu.push (quantumObservation order)).mass y=0) :
    quantumRow order mu y=mu.mixture (fun h=>FiniteLaw.point
      (quantumObservation order (scheduleMicroNext h))) :=
  true_row_unsupported mu _ _ y hy

theorem classical_supported_terminal (mu : FiniteLaw (ClassicalHost order L))
    (y : GridState (n+1)) (hy : 0<(mu.push (classicalObservation order)).mass y)
    (ht : y.1=terminalClock (n+1)) : classicalRow order mu y=FiniteLaw.point y :=
  grid_conditional_terminal mu (classicalObservation order) (fun _=>rfl) y hy ht
theorem quantum_supported_terminal (mu : FiniteLaw (QuantumHost order L))
    (y : GridState (n+1)) (hy : 0<(mu.push (quantumObservation order)).mass y)
    (ht : y.1=terminalClock (n+1)) : quantumRow order mu y=FiniteLaw.point y :=
  grid_conditional_terminal mu (quantumObservation order) (fun _=>rfl) y hy ht

private theorem event_or_le {X : Type*} [Fintype X] (mu : FiniteLaw X) (P Q : X→Prop) :
    eventMass mu (fun x=>P x ∨ Q x)≤eventMass mu P+eventMass mu Q := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq,mu.nonneg x]

/-- RAW entropy-event return. No TV estimate or desired row is an input. -/
theorem classical_TV_window_return (mu : FiniteLaw (ClassicalHost order L))
    (W : Finset (EvaporationClock (n+1))) :
    TV (classicalJoint order mu) (classicalCandidate order mu)≤
      eventMass mu (fun h=>h.1∈shifted W)+
      eventMass mu (fun h=>¬ClassicalGood order W h.2.1) := by
  rw [← classical_weighted_eq_jointTV,classical_weighted_eq_mismatch]
  apply le_trans (eventMass_mono mu _ (fun h=>h.1∈shifted W ∨ ¬ClassicalGood order W h.2.1) ?_)
    (event_or_le mu _ _)
  intro h hm
  by_cases hg : ClassicalGood order W h.2.1
  · exact Or.inl (classical_mismatch_only_shifted order W h hg hm)
  · exact Or.inr hg

theorem quantum_TV_window_return (mu : FiniteLaw (QuantumHost order L))
    (W : Finset (EvaporationClock (n+1))) :
    TV (quantumJoint order mu) (quantumCandidate order mu)≤
      eventMass mu (fun h=>h.1∈shifted W)+
      eventMass mu (fun h=>¬QuantumGood order W h.2.1) := by
  rw [← quantum_weighted_eq_jointTV,quantum_weighted_eq_mismatch]
  apply le_trans (eventMass_mono mu _ (fun h=>h.1∈shifted W ∨ ¬QuantumGood order W h.2.1) ?_)
    (event_or_le mu _ _)
  intro h hm
  by_cases hg : QuantumGood order W h.2.1
  · exact Or.inl (quantum_mismatch_only_shifted order W h hg hm)
  · exact Or.inr hg

#print axioms actual_empty_suffix
#print axioms classical_observation_native
#print axioms quantum_observation_native
#print axioms classical_quarter_bin
#print axioms quantum_quarter_bin
#print axioms classical_terminal_match
#print axioms quantum_terminal_match
#print axioms classical_mismatch_only_shifted
#print axioms quantum_mismatch_only_shifted
#print axioms classical_candidate_mass
#print axioms quantum_candidate_mass
#print axioms classical_joint_disintegration
#print axioms quantum_joint_disintegration
#print axioms classical_weighted_eq_jointTV
#print axioms quantum_weighted_eq_jointTV
#print axioms classical_weighted_eq_mismatch
#print axioms quantum_weighted_eq_mismatch
#print axioms classical_null_row
#print axioms quantum_null_row
#print axioms classical_supported_terminal
#print axioms quantum_supported_terminal
#print axioms classical_TV_window_return
#print axioms quantum_TV_window_return

end SixBirdsBH.Closure.Approximate.NativeLaw
