import SixBirdsBH.Limits.NativeEscapeDepth
import SixBirdsBH.Limits.NativeRoundedProfile

/-!
Same-source rounded saturation and exact recovery/budget profiles. The initial
word length is the maximum of the independently constructed mixing and escape
depths. Every coordinate uses ONE retained history and ONE formation member.
The universal QuarticEscapeInput is an explicit EXTERNAL BB-tool premise;
neither BB applicability nor a native asymptotic source theorem is asserted
without it. Empty diary and isolated clock-zero budgets retain their separate
checked NativeEmptyDiary/NativeTimeReturn meanings.
-/

noncomputable section
open scoped BigOperators Topology

namespace SixBirdsBH.Limits.NativeJointProfile
attribute [local instance] Classical.propDecidable
open Filter SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Prediction
open NativeWordSource NativeEscapeBudget NativeEscapeDepth
open NativeSaturationReturn NativeSaturationTime NativeSaturationProfile
open NativeRoundedSaturation NativeRoundedProfile UniformPurity
open EarlyClassical

universe u
section FiniteSource
variable {D F Z : Type u} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z] {n : ℕ}

/-- Actual declared initial iid word length on the original physical carrier. -/
def jointDepth (order : ClassicalWires D F Z ≃ Fin (n+1)) (B decay : ℝ) : ℕ :=
  max (nativeMixingDepth (ClassicalWires D F Z)) (sufficientDepth (n+1) B decay)

theorem jointDepth_mixing (order : ClassicalWires D F Z ≃ Fin (n+1)) (B decay : ℝ) :
    nativeMixingDepth (ClassicalWires D F Z) ≤ jointDepth order B decay := Nat.le_max_left _ _

theorem jointDepth_escape (order : ClassicalWires D F Z ≃ Fin (n+1)) (B decay : ℝ) :
    sufficientDepth (n+1) B decay ≤ jointDepth order B decay := Nat.le_max_right _ _

/-- Independent formation sampling does not change any history-only event. -/
theorem history_event_lift (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (P : NativeHistory order L depth → Prop) :
    eventMass (formationHistoryLaw (F:=F) order L depth) (fun x => P x.2) =
      eventMass (nativeHistoryLaw order L depth) P := by
  change PurityProfileBound.eventMass (formationHistoryLaw (F:=F) order L depth)
    (fun x => P x.2) = PurityProfileBound.eventMass (nativeHistoryLaw order L depth) P
  rw [formation_event_mass]
  change (∑ f : F → Bool, (FiniteLaw.uniform (F → Bool)).mass f *
    eventMass (nativeHistoryLaw order L depth) P) = _
  rw [← Finset.sum_mul, (FiniteLaw.uniform (F → Bool)).total, one_mul]
  rfl

def jointFailureBill (j N w : ℕ) : ℝ :=
  Real.exp (-(N : ℝ)) + precisionCost j * profileFailure N w

theorem jointFailureBill_formula (j N w : ℕ) :
    jointFailureBill j N w = Real.exp (-(N : ℝ)) +
      2 * precisionCost j * ((4 : ℝ)^(-(w : ℤ)) + (2 : ℝ)^(-3*(N : ℤ))) := by
  unfold jointFailureBill profileFailure
  ring

/-- A stronger event than a coordinatewise deviation: recovery retains its
exact simultaneous finite profile, while both actual rounded saturation
coordinates are tested at the same tolerance and on the same sample. -/
def jointFailureProbability (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (B decay : ℝ)
    (depth : Fin n → ℕ) (d : D → Bool) (ε : ℝ) : ℝ :=
  eventMass (formationHistoryLaw (F:=F) order (jointDepth order B decay) depth)
    (fun x => ¬PhysicalReturn order x.2 ∨ roundedJointOutside j hj order d ε x)

theorem jointFailureProbability_nonneg (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (B decay : ℝ)
    (depth : Fin n → ℕ) (d : D → Bool) (ε : ℝ) :
    0 ≤ jointFailureProbability j hj order B decay depth d ε :=
  RecoveryFailure.event_mass_nonneg _ _

theorem jointFailureProbability_antitone (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (B decay : ℝ)
    (depth : Fin n → ℕ) (d : D → Bool) (ε η : ℝ) (hεη : ε ≤ η) :
    jointFailureProbability j hj order B decay depth d η ≤
      jointFailureProbability j hj order B decay depth d ε := by
  apply finite_event_mass_mono
  intro x hx
  rcases hx with hp | hs
  · exact Or.inl hp
  · apply Or.inr
    exact hs.elim (fun h => Or.inl (lt_of_le_of_lt hεη h))
      (fun h => Or.inr (lt_of_le_of_lt hεη h))

/-- Finite joint return, conditional on precisely the same universal escape
tool, with mixing independently earned at the chosen maximum length. -/
theorem joint_finite_radius (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (B decay : ℝ)
    (depth : Fin n → ℕ) (p : D) (d : D → Bool) (w : ℕ)
    (hN : 4 ≤ n+1) (hB : 1 ≤ B) (hd : 0 < decay)
    (hEscape : QuarticEscapeInput (ClassicalWires D F Z) (jointDepth order B decay) B decay) :
    jointFailureProbability j hj order B decay depth d
      (profileRadius (n+1) (Fintype.card D) w) ≤ jointFailureBill j (n+1) w := by
  let L := jointDepth order B decay
  let μ := formationHistoryLaw (F:=F) order L depth
  have hr : eventMass μ (fun x => ¬PhysicalReturn order x.2) ≤
      Real.exp (-((n+1 : ℕ) : ℝ)) := by
    dsimp only [μ]
    rw [history_event_lift order L depth (fun h => ¬PhysicalReturn order h)]
    exact native_physical_failure_exp_bound order p hN B decay hB hd
      (jointDepth_escape order B decay) hEscape
  have hs := rounded_joint_finite_radius j hj order L depth
    (jointDepth_mixing order B decay) d w
  have hu := RecoveryTime.event_mass_or_le μ (fun x => ¬PhysicalReturn order x.2)
    (roundedJointOutside j hj order d (profileRadius (n+1) (Fintype.card D) w))
  exact hu.trans (add_le_add hr hs)

/-- All six normalized recovery/budget coordinates, with a declared positive
actual clock and its limiting normalized clock parameter tau. -/
def recoveryOutside (order : ClassicalWires D F Z ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (h : NativeHistory order L depth)
    (c : EvaporationClock (n+1)) (tau ε : ℝ) : Prop :=
  ε < |(NativeTimeReturn.descriptiveCollapse (nativeSampledSchedule order h) : ℝ) /
    ((n+1 : ℕ) : ℝ)| ∨
  ε < |(NativeTimeReturn.classicalCollapse (nativeSampledSchedule order h) : ℝ) /
    ((n+1 : ℕ) : ℝ) - 1| ∨
  ε < |(NativeTimeReturn.coherentCollapse (nativeSampledSchedule order h) : ℝ) /
    ((n+1 : ℕ) : ℝ) - 1| ∨
  ε < |(NativeBudgetReturn.descriptiveBudget (nativeSampledSchedule order h) c : ℝ) /
    ((n+1 : ℕ) : ℝ)| ∨
  ε < |(NativeBudgetReturn.classicalBudget (nativeSampledSchedule order h) c : ℝ) /
    ((n+1 : ℕ) : ℝ) - (1-tau)| ∨
  ε < |(NativeBudgetReturn.coherentBudget (nativeSampledSchedule order h) c : ℝ) /
    ((n+1 : ℕ) : ℝ) - (1-tau)|

theorem physical_return_not_outside (order : ClassicalWires D F Z ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (h : NativeHistory order L depth)
    (hp : PhysicalReturn order h) (c : EvaporationClock (n+1)) (hc : 0 < c.val)
    (tau ε : ℝ) (hεtime : 1 / ((n+1 : ℕ) : ℝ) ≤ ε)
    (hεclock : |(c.val : ℝ) / ((n+1 : ℕ) : ℝ) - tau| ≤ ε) :
    ¬recoveryOutside order h c tau ε := by
  rcases hp with ⟨hb,hd,hcl,hq⟩
  obtain ⟨bd,bc,bq⟩ := hb c hc
  have hcN : c.val ≤ n+1 := by have ht:=c.isLt; omega
  have hNz : (((n+1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hquot : (((n+1-c.val : ℕ) : ℝ)) / ((n+1 : ℕ) : ℝ) =
      1 - (c.val : ℝ) / ((n+1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hcN]
    field_simp [hNz]
  have habs : |(((n+1-c.val : ℕ) : ℝ)) / ((n+1 : ℕ) : ℝ) - (1-tau)| =
      |(c.val : ℝ) / ((n+1 : ℕ) : ℝ) - tau| := by
    rw [hquot, show (1 - (c.val : ℝ) / ((n+1 : ℕ) : ℝ)) - (1-tau) =
      tau - (c.val : ℝ) / ((n+1 : ℕ) : ℝ) by ring, abs_sub_comm]
  have hnon : 0 ≤ 1 / ((n+1 : ℕ) : ℝ) := by positivity
  intro hx
  simp only [recoveryOutside, hd, hcl, hq, bd, bc, bq, Nat.cast_zero, Nat.cast_one,
    zero_div, div_self hNz, sub_self, sub_zero, abs_zero, habs, abs_of_nonneg hnon] at hx
  rcases hx with hh | hh | hh | hh | hh | hh <;> linarith

/-- All EIGHT normalized coordinates tested jointly on the same sample:
two rounded saturation times, three recovery times, and three budgets. -/
def normalizedJointDeviationProbability (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (B decay : ℝ)
    (depth : Fin n → ℕ) (d : D → Bool) (c : EvaporationClock (n+1)) (tau ε : ℝ) : ℝ :=
  eventMass (formationHistoryLaw (F:=F) order (jointDepth order B decay) depth)
    (fun x => roundedJointOutside j hj order d ε x ∨ recoveryOutside order x.2 c tau ε)

theorem normalized_joint_le_failure (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (B decay : ℝ)
    (depth : Fin n → ℕ) (d : D → Bool) (c : EvaporationClock (n+1)) (hc : 0 < c.val)
    (tau ε : ℝ) (hεtime : 1 / ((n+1 : ℕ) : ℝ) ≤ ε)
    (hεclock : |(c.val : ℝ) / ((n+1 : ℕ) : ℝ) - tau| ≤ ε) :
    normalizedJointDeviationProbability j hj order B decay depth d c tau ε ≤
      jointFailureProbability j hj order B decay depth d ε := by
  apply finite_event_mass_mono
  intro x hx
  rcases hx with hs | hr
  · exact Or.inr hs
  · by_cases hp : PhysicalReturn order x.2
    · exact False.elim (physical_return_not_outside order x.2 hp c hc tau ε hεtime hεclock hr)
    · exact Or.inl hp

/-- Actual original uniform diary/formation catalogue together with one
retained native history. Association is (diary,(formation,history)). -/
def catalogueLaw (order : ClassicalWires D F Z ≃ Fin (n+1)) (B decay : ℝ)
    (depth : Fin n → ℕ) :
    FiniteLaw ((D → Bool) × ((F → Bool) × NativeHistory order (jointDepth order B decay) depth)) :=
  FiniteLaw.uniform _

theorem catalogueLaw_mass (order : ClassicalWires D F Z ≃ Fin (n+1)) (B decay : ℝ)
    (depth : Fin n → ℕ)
    (x : (D → Bool) × ((F → Bool) × NativeHistory order (jointDepth order B decay) depth)) :
    (catalogueLaw order B decay depth).mass x =
      (FiniteLaw.uniform (D → Bool)).mass x.1 *
        (formationHistoryLaw (F:=F) order (jointDepth order B decay) depth).mass x.2 := by
  simp only [catalogueLaw, formationHistoryLaw, FiniteLaw.uniform, Fintype.card_prod,
    Nat.cast_mul, mul_inv_rev]
  ring

theorem catalogue_event_average (order : ClassicalWires D F Z ≃ Fin (n+1)) (B decay : ℝ)
    (depth : Fin n → ℕ)
    (P : (D → Bool) × ((F → Bool) × NativeHistory order (jointDepth order B decay) depth) → Prop) :
    eventMass (catalogueLaw order B decay depth) P =
      ∑ d : D → Bool, (FiniteLaw.uniform (D → Bool)).mass d *
        eventMass (formationHistoryLaw (F:=F) order (jointDepth order B decay) depth)
          (fun x => P (d,x)) := by
  unfold eventMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [catalogueLaw_mass]
  by_cases hp : P (d,x) <;> simp [hp]

def catalogueJointFailureProbability (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (B decay : ℝ)
    (depth : Fin n → ℕ) (ε : ℝ) : ℝ :=
  eventMass (catalogueLaw order B decay depth)
    (fun x => ¬PhysicalReturn order x.2.2 ∨ roundedJointOutside j hj order x.1 ε x.2)

/-- Diary labels are averaged with their normalized original prior, rather
than charged as another union factor. -/
theorem catalogue_joint_finite_radius (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (B decay : ℝ)
    (depth : Fin n → ℕ) (p : D) (w : ℕ)
    (hN : 4 ≤ n+1) (hB : 1 ≤ B) (hd : 0 < decay)
    (hEscape : QuarticEscapeInput (ClassicalWires D F Z) (jointDepth order B decay) B decay) :
    catalogueJointFailureProbability j hj order B decay depth
      (profileRadius (n+1) (Fintype.card D) w) ≤ jointFailureBill j (n+1) w := by
  rw [catalogueJointFailureProbability, catalogue_event_average]
  calc
    _ ≤ ∑ d : D → Bool, (FiniteLaw.uniform (D → Bool)).mass d * jointFailureBill j (n+1) w := by
      apply Finset.sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_left (joint_finite_radius j hj order B decay depth p d w
        hN hB hd hEscape) ((FiniteLaw.uniform (D → Bool)).nonneg d)
    _ = _ := by rw [← Finset.sum_mul, (FiniteLaw.uniform (D → Bool)).total, one_mul]

/-- Earned dimension bounds for both actual rounded first-hit clocks. -/
theorem rounded_times_bounds (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (d : D → Bool) (f : F → Bool) :
    (n+1)/2 ≤ roundedClassicalTime j hj order h d f ∧
    roundedClassicalTime j hj order h d f ≤ n+1 ∧
    (n+1)/2 ≤ roundedQuantumTime j hj order h f ∧
    roundedQuantumTime j hj order h f ≤ n+1 := by
  have hcl := roundedTime_lower j hj order h (classicalScheduleInitial (Z:=Z) d f)
    (by simpa [Basis, Qubit] using classical_original_physical_purity (Z:=Z) d f)
  have hcu := (roundedTime_spec j hj order h (classicalScheduleInitial (Z:=Z) d f)
    (by simpa [Basis, Qubit] using classical_original_physical_purity (Z:=Z) d f)).1
  have hql := roundedTime_lower j hj order h (quantumScheduleInitial (D:=D) (Z:=Z) f)
    (by simpa only [one_div] using quantum_original_physical_purity (D:=D) (Z:=Z) f)
  have hqu := (roundedTime_spec j hj order h (quantumScheduleInitial (D:=D) (Z:=Z) f)
    (by simpa only [one_div] using quantum_original_physical_purity (D:=D) (Z:=Z) f)).1
  change (n+1+Fintype.card (Fin 0))/2 ≤ roundedClassicalTime j hj order h d f at hcl
  change roundedClassicalTime j hj order h d f ≤ n+1 at hcu
  change (n+1+Fintype.card D)/2 ≤ roundedQuantumTime j hj order h f at hql
  change roundedQuantumTime j hj order h f ≤ n+1 at hqu
  simp only [Fintype.card_fin, Nat.add_zero] at hcl
  exact ⟨hcl, hcu, by omega, hqu⟩

/-- Failure of either desired descriptive ordering, or an operational or
coherent collapse preceding either saturation clock, on the same sample. -/
def orderingFailure (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (d : D → Bool) (x : (F → Bool) × NativeHistory order L depth) : Prop :=
  ¬(NativeTimeReturn.descriptiveCollapse (nativeSampledSchedule order x.2) <
      roundedClassicalTime j hj order x.2 d x.1 ∧
    NativeTimeReturn.descriptiveCollapse (nativeSampledSchedule order x.2) <
      roundedQuantumTime j hj order x.2 x.1) ∨
  NativeTimeReturn.classicalCollapse (nativeSampledSchedule order x.2) <
    roundedClassicalTime j hj order x.2 d x.1 ∨
  NativeTimeReturn.classicalCollapse (nativeSampledSchedule order x.2) <
    roundedQuantumTime j hj order x.2 x.1 ∨
  NativeTimeReturn.coherentCollapse (nativeSampledSchedule order x.2) <
    roundedClassicalTime j hj order x.2 d x.1 ∨
  NativeTimeReturn.coherentCollapse (nativeSampledSchedule order x.2) <
    roundedQuantumTime j hj order x.2 x.1

theorem physical_return_ordering (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (d : D → Bool) (x : (F → Bool) × NativeHistory order L depth)
    (hN : 4 ≤ n+1) (hp : PhysicalReturn order x.2) : ¬orderingFailure j hj order d x := by
  obtain ⟨hcl,hcu,hql,hqu⟩ := rounded_times_bounds j hj order x.2 d x.1
  rcases hp with ⟨_,hd,hc,hq⟩
  simp only [orderingFailure, hd, hc, hq]
  omega

/-- Exact ordering failure is bounded by the recovery escape bill alone;
no entropy concentration or monotonicity in word length is needed. -/
theorem ordering_failure_exp_bound (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (B decay : ℝ)
    (depth : Fin n → ℕ) (p : D) (d : D → Bool)
    (hN : 4 ≤ n+1) (hB : 1 ≤ B) (hd : 0 < decay)
    (hEscape : QuarticEscapeInput (ClassicalWires D F Z) (jointDepth order B decay) B decay) :
    eventMass (formationHistoryLaw (F:=F) order (jointDepth order B decay) depth)
      (orderingFailure j hj order d) ≤ Real.exp (-((n+1 : ℕ) : ℝ)) := by
  have hm : eventMass (formationHistoryLaw (F:=F) order (jointDepth order B decay) depth)
      (orderingFailure j hj order d) ≤
      eventMass (formationHistoryLaw (F:=F) order (jointDepth order B decay) depth)
        (fun x => ¬PhysicalReturn order x.2) := by
    apply finite_event_mass_mono
    intro x hx hp
    exact physical_return_ordering j hj order d x hN hp hx
  apply hm.trans
  rw [history_event_lift order (jointDepth order B decay) depth
    (fun h => ¬PhysicalReturn order h)]
  exact native_physical_failure_exp_bound order p hN B decay hB hd
    (jointDepth_escape order B decay) hEscape

/-- The explicit same-source finite failure bill vanishes in the earned
square-root window. It does not depend on the external escape constants. -/
theorem jointFailureBill_sqrt_limit (j : ℕ) (hj : 0 < j)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun r => jointFailureBill j (N r) (Nat.sqrt (N r))) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp hN)
  have hp := rounded_failure_sqrt_limit j hj N hN
  simpa only [jointFailureBill, add_zero] using he.add hp

end FiniteSource

section GrowingFamilies
variable {D : Type u} [Fintype D] [DecidableEq D] [Nonempty D]
  {F Z : ℕ → Type u} [∀ r, Fintype (F r)] [∀ r, DecidableEq (F r)]
  [∀ r, Fintype (Z r)] [∀ r, DecidableEq (Z r)]

/-- Joint convergence of the stronger exact-profile/rounded-saturation event.
Formation regimes, suffix depths, and the BB constants may all vary with size;
the only imported analytic premise is the displayed universal source law. -/
theorem joint_failure_convergence (j : ℕ) (hj : 0 < j) (n : ℕ → ℕ)
    (order : ∀ r, ClassicalWires D (F r) (Z r) ≃ Fin (n r+1))
    (depth : ∀ r, Fin (n r) → ℕ) (B decay : ℕ → ℝ) (p : D) (d : D → Bool)
    (hN : Tendsto (fun r => n r+1) atTop atTop)
    (hB : ∀ r, 1 ≤ B r) (hd : ∀ r, 0 < decay r)
    (hEscape : ∀ r, 4 ≤ n r+1 → QuarticEscapeInput (ClassicalWires D (F r) (Z r))
      (jointDepth (order r) (B r) (decay r)) (B r) (decay r))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun r => jointFailureProbability j hj (order r) (B r) (decay r) (depth r) d ε)
      atTop (𝓝 0) := by
  let R := fun r => profileRadius (n r+1) (Fintype.card D) (Nat.sqrt (n r+1))
  have hR : Tendsto R atTop (𝓝 0) :=
    profileRadius_sqrt_limit (fun r => n r+1) (Fintype.card D) (fun r => Nat.succ_pos _) hN
  have hs : ∀ᶠ r in atTop, R r ≤ ε :=
    (hR.eventually (eventually_lt_nhds hε)).mono (fun _ hr => hr.le)
  have hlarge : ∀ᶠ r in atTop, 4 ≤ n r+1 := hN.eventually (eventually_ge_atTop 4)
  have hb := jointFailureBill_sqrt_limit j hj (fun r => n r+1) hN
  apply squeeze_zero'
    (Eventually.of_forall (fun r => jointFailureProbability_nonneg j hj
      (order r) (B r) (decay r) (depth r) d ε)) ?_ hb
  filter_upwards [hs, hlarge] with r hr hr4
  exact (jointFailureProbability_antitone j hj (order r) (B r) (decay r) (depth r) d
    (R r) ε hr).trans
      (joint_finite_radius j hj (order r) (B r) (decay r) (depth r) p d
        (Nat.sqrt (n r+1)) hr4 (hB r) (hd r) (hEscape r hr4))

/-- The same strong joint return under the FULL original uniform diary and
formation catalogue prior. Normalized averaging incurs no diary union factor. -/
theorem catalogue_joint_failure_convergence (j : ℕ) (hj : 0 < j) (n : ℕ → ℕ)
    (order : ∀ r, ClassicalWires D (F r) (Z r) ≃ Fin (n r+1))
    (depth : ∀ r, Fin (n r) → ℕ) (B decay : ℕ → ℝ) (p : D)
    (hN : Tendsto (fun r => n r+1) atTop atTop)
    (hB : ∀ r, 1 ≤ B r) (hd : ∀ r, 0 < decay r)
    (hEscape : ∀ r, 4 ≤ n r+1 → QuarticEscapeInput (ClassicalWires D (F r) (Z r))
      (jointDepth (order r) (B r) (decay r)) (B r) (decay r))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun r => catalogueJointFailureProbability j hj (order r)
      (B r) (decay r) (depth r) ε) atTop (𝓝 0) := by
  let R := fun r => profileRadius (n r+1) (Fintype.card D) (Nat.sqrt (n r+1))
  have hR : Tendsto R atTop (𝓝 0) :=
    profileRadius_sqrt_limit (fun r => n r+1) (Fintype.card D) (fun r => Nat.succ_pos _) hN
  have hs : ∀ᶠ r in atTop, R r ≤ ε :=
    (hR.eventually (eventually_lt_nhds hε)).mono (fun _ hr => hr.le)
  have hlarge : ∀ᶠ r in atTop, 4 ≤ n r+1 := hN.eventually (eventually_ge_atTop 4)
  have hb := jointFailureBill_sqrt_limit j hj (fun r => n r+1) hN
  apply squeeze_zero'
    (Eventually.of_forall (fun r => RecoveryFailure.event_mass_nonneg _ _)) ?_ hb
  filter_upwards [hs, hlarge] with r hr hr4
  have hm : catalogueJointFailureProbability j hj (order r) (B r) (decay r) (depth r) ε ≤
      catalogueJointFailureProbability j hj (order r) (B r) (decay r) (depth r) (R r) := by
    apply finite_event_mass_mono
    intro x hx
    rcases hx with hp | hh
    · exact Or.inl hp
    · exact Or.inr (hh.elim (fun h => Or.inl (lt_of_le_of_lt hr h))
        (fun h => Or.inr (lt_of_le_of_lt hr h)))
  exact hm.trans (catalogue_joint_finite_radius j hj (order r) (B r) (decay r)
    (depth r) p (Nat.sqrt (n r+1)) hr4 (hB r) (hd r) (hEscape r hr4))

/-- Actual normalized joint limits (1/2,1/2;0,1,1;0,1-tau,1-tau).
The selected clock may approach tau=0, provided it is eventually positive;
the isolated clock-zero and empty-diary theorems are not overwritten. -/
theorem normalized_joint_convergence (j : ℕ) (hj : 0 < j) (n : ℕ → ℕ)
    (order : ∀ r, ClassicalWires D (F r) (Z r) ≃ Fin (n r+1))
    (depth : ∀ r, Fin (n r) → ℕ) (B decay : ℕ → ℝ) (p : D) (d : D → Bool)
    (hN : Tendsto (fun r => n r+1) atTop atTop)
    (hB : ∀ r, 1 ≤ B r) (hd : ∀ r, 0 < decay r)
    (hEscape : ∀ r, 4 ≤ n r+1 → QuarticEscapeInput (ClassicalWires D (F r) (Z r))
      (jointDepth (order r) (B r) (decay r)) (B r) (decay r))
    (clock : ∀ r, EvaporationClock (n r+1)) (tau : ℝ)
    (hc : ∀ᶠ r in atTop, 0 < (clock r).val)
    (htau : Tendsto (fun r => ((clock r).val : ℝ) / ((n r+1 : ℕ) : ℝ)) atTop (𝓝 tau))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun r => normalizedJointDeviationProbability j hj (order r)
      (B r) (decay r) (depth r) d (clock r) tau ε) atTop (𝓝 0) := by
  have hi : Tendsto (fun r => (1 : ℝ) / ((n r+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp hN)
  have ha : Tendsto (fun r => |((clock r).val : ℝ) / ((n r+1 : ℕ) : ℝ) - tau|)
      atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (htau.sub_const tau).abs
  have his := hi.eventually (eventually_lt_nhds hε)
  have has := ha.eventually (eventually_lt_nhds hε)
  have hjoint := joint_failure_convergence j hj n order depth B decay p d
    hN hB hd hEscape ε hε
  apply squeeze_zero'
    (Eventually.of_forall (fun r => RecoveryFailure.event_mass_nonneg _ _)) ?_ hjoint
  filter_upwards [hc, his, has] with r hcr hir har
  exact normalized_joint_le_failure j hj (order r) (B r) (decay r) (depth r) d (clock r)
    hcr tau ε hir.le har.le

/-- Thus descriptive-before-saturation has probability tending to one, and
operational/coherent-before-saturation have probability tending to zero.
Both rounded saturation clocks are covered jointly in this failure event. -/
theorem ordering_failure_convergence (j : ℕ) (hj : 0 < j) (n : ℕ → ℕ)
    (order : ∀ r, ClassicalWires D (F r) (Z r) ≃ Fin (n r+1))
    (depth : ∀ r, Fin (n r) → ℕ) (B decay : ℕ → ℝ) (p : D) (d : D → Bool)
    (hN : Tendsto (fun r => n r+1) atTop atTop)
    (hB : ∀ r, 1 ≤ B r) (hd : ∀ r, 0 < decay r)
    (hEscape : ∀ r, 4 ≤ n r+1 → QuarticEscapeInput (ClassicalWires D (F r) (Z r))
      (jointDepth (order r) (B r) (decay r)) (B r) (decay r)) :
    Tendsto (fun r => eventMass (formationHistoryLaw (F:=F r) (order r)
      (jointDepth (order r) (B r) (decay r)) (depth r))
      (orderingFailure j hj (order r) d)) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp hN)
  have hlarge : ∀ᶠ r in atTop, 4 ≤ n r+1 := hN.eventually (eventually_ge_atTop 4)
  apply squeeze_zero'
    (Eventually.of_forall (fun r => RecoveryFailure.event_mass_nonneg _ _)) ?_ he
  apply hlarge.mono
  intro r hr
  exact ordering_failure_exp_bound j hj (order r) (B r) (decay r) (depth r) p d
    hr (hB r) (hd r) (hEscape r hr)

end GrowingFamilies

#print axioms jointDepth
#print axioms jointDepth_mixing
#print axioms jointDepth_escape
#print axioms history_event_lift
#print axioms jointFailureBill
#print axioms jointFailureBill_formula
#print axioms jointFailureProbability
#print axioms jointFailureProbability_nonneg
#print axioms jointFailureProbability_antitone
#print axioms joint_finite_radius
#print axioms recoveryOutside
#print axioms physical_return_not_outside
#print axioms normalizedJointDeviationProbability
#print axioms normalized_joint_le_failure
#print axioms catalogueLaw
#print axioms catalogueLaw_mass
#print axioms catalogue_event_average
#print axioms catalogueJointFailureProbability
#print axioms catalogue_joint_finite_radius
#print axioms rounded_times_bounds
#print axioms orderingFailure
#print axioms physical_return_ordering
#print axioms ordering_failure_exp_bound
#print axioms jointFailureBill_sqrt_limit
#print axioms joint_failure_convergence
#print axioms catalogue_joint_failure_convergence
#print axioms normalized_joint_convergence
#print axioms ordering_failure_convergence

end SixBirdsBH.Limits.NativeJointProfile
