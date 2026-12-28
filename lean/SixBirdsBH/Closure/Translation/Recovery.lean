import SixBirdsBH.Recovery.BudgetIntervals
import SixBirdsBH.Recovery.CollapseTimes
import SixBirdsBH.Recovery.AveragedCatalog
import SixBirdsBH.Recovery.MeasurePrepare
import SixBirdsBH.Recovery.BellMixtures
import SixBirdsBH.Recovery.CoherentCollapse

/-! Exact recovery translation on the original finite schedule sources.

The targets below are independently stated physical/descriptive predicates:
source separation, one POVM on the actual formation-purified physical access
state, and one quantum channel recovering the actual entangled diary. Their
residuals count the missing INTERIOR wires beyond a declared at-most budget.
They are not definitions of the target as a zero residual.

The fixed-POVM averaging converse is earned from nonnegative probabilities,
their upper bound one, and full-support uniform formation averaging. E_F is
inaccessible; coherent Ref is retained. No finite-code optimum replaces an
unrestricted-channel recovery criterion, and no classical/coherent budget
equality, native implementation cost, or gravitational recognition is asserted.
-/
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsBH.Closure.Translation.Recovery

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
attribute [local instance] Classical.propDecidable

private theorem povm_nonneg {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (M : FinitePOVM I A) (a : A) (rho : Density I) :
    0 ≤ outcomeProbability M a rho := by
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (M.positive a)
  unfold outcomeProbability
  rw [hB,← Matrix.trace_mul_cycle B rho.matrix Bᴴ]
  exact (Complex.le_def.mp (rho.positive.mul_mul_conjTranspose_same B).trace_nonneg).1

private theorem povm_le_one {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (M : FinitePOVM I A) (a : A) (rho : Density I) :
    outcomeProbability M a rho ≤ 1 := by
  have h := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun a => outcomeProbability M a rho)
    (fun a _ => povm_nonneg M a rho) (Finset.mem_univ a)
  rwa [outcomeProbability_sum M rho] at h

private theorem uniform_extreme {A : Type*} [Fintype A] [Nonempty A]
    (p : A → ℝ) (hp : ∀ a,0≤p a) (hle : ∀ a,p a≤1)
    (r : ℝ) (hr : r=0 ∨ r=1)
    (havg : (Fintype.card A : ℝ)⁻¹ * ∑ a,p a = r) : ∀ a,p a=r := by
  have hn : (Fintype.card A : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : ∑ a,p a=(Fintype.card A : ℝ)*r := by
    have h := congrArg (fun x : ℝ => (Fintype.card A : ℝ)*x) havg
    simpa only [← mul_assoc,mul_inv_cancel₀ hn,one_mul] using h
  rcases hr with rfl | rfl
  · rw [mul_zero] at hs
    intro a
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hp a)).mp hs a (Finset.mem_univ a)
  · have hf : ∑ a,(1-p a)=0 := by
      rw [Finset.sum_sub_distrib,hs]
      simp
    intro a
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => sub_nonneg.mpr (hle a))).mp hf a (Finset.mem_univ a)
    linarith

variable {D F Z : Type*} {n : ℕ}
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z]
  {order : ClassicalWires D F Z ≃ Fin n}

/-- The SAME complete POVM is exact on the formation average iff it is exact
on every original formation input. This is stronger than existence of some
decoder and uses the actual full-support formation mean, not label descent. -/
theorem averaged_measurement_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (M : FinitePOVM (Basis (Selected (accessSet (order:=order) c J))) (Option (D → Bool))) :
    (∀ d a : D → Bool,outcomeProbability M (some a) (averagedClassicalAccessDensity S c J d)=
      if d=a then 1 else 0) ↔
    (∀ (d : D → Bool) (f : F → Bool) (a : D → Bool),
      outcomeProbability M (some a) (classicalAccessDensity S c J d f)=if d=a then 1 else 0) := by
  constructor
  · intro hM d f a
    have ha := hM d a
    rw [outcomeProbability_uniform_mixture M (some a) _ _
      (classical_access_average_matrix S c J d)] at ha
    exact uniform_extreme
      (fun f : F → Bool => outcomeProbability M (some a) (classicalAccessDensity S c J d f))
      (fun f => povm_nonneg M (some a) _) (fun f => povm_le_one M (some a) _)
      (if d=a then 1 else 0) (by by_cases h:d=a <;> simp [h]) ha f
  · exact classical_measurement_averaged_return S c J M

/-- Physical-source interpretation with E_F inaccessible: one measurement on
the ACTUAL selected marginal of the original purification is equivalent to
one measurement uniform over every original unknown formation input. -/
theorem classical_source_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    OperationalClassicalRecovery
      (fun d : D → Bool => selectedDensity (accessSet (order:=order) c J)
        (S.state (classicalFormationPurified (F:=F) (Z:=Z) d) c.val)) id ↔
      ClassicalOperational S c J := by
  constructor
  · rintro ⟨M,hM⟩
    have ha : ∀ d a : D → Bool,
        outcomeProbability M (some a) (averagedClassicalAccessDensity S c J d)=
          if d=a then 1 else 0 := by
      intro d a
      rw [← classical_purified_access_return S c J d]
      exact hM d a
    have hf := (averaged_measurement_iff S c J M).mp ha
    exact ⟨M,fun l a => hf l.1 l.2 a⟩
  · rintro ⟨M,hM⟩
    have ha := (averaged_measurement_iff S c J M).mpr (fun d f a => hM (d,f) a)
    refine ⟨M,?_⟩
    intro d a
    change outcomeProbability M (some a)
      (selectedDensity (accessSet (order:=order) c J)
        (S.state (classicalFormationPurified (F:=F) (Z:=Z) d) c.val)) =
      if d=a then 1 else 0
    rw [classical_purified_access_return S c J d]
    exact ha d a

/-- The coherent source retains Ref and the inaccessible E_F in its actual
purification. Recovery of this source is equivalent to one channel uniform
over formation, with Ref entanglement preserved, by the accepted Bell-mixture
and decoupling returns. No known-state preparation channel can meet this
criterion merely by reproducing a diary basis catalog. -/
theorem coherent_source_iff_uniform (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    CoherentRecovery (referenceAccess (coherentScheduleState S c J)) ↔
      UniformCoherentRecovery S c J :=
  (coherent_schedule_decoupled_iff_recovery S c J).symm.trans
    (coherent_schedule_uniform_iff S c J)

/-- Actual source separation at some legal access subset using at most b
interior wires. This descriptive predicate itself makes no code-cost claim. -/
def DescriptiveTarget (S : LegalSchedule order) (c : EvaporationClock n) (b : ℕ) : Prop :=
  ∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧ J.card≤b ∧
    ClassicalDescriptive S c J

/-- One actual POVM, uniform over diary values, on the original physical
access marginal with the formation purification held inaccessible. -/
def ClassicalTarget (S : LegalSchedule order) (c : EvaporationClock n) (b : ℕ) : Prop :=
  ∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧ J.card≤b ∧
    OperationalClassicalRecovery
      (fun d : D → Bool => selectedDensity (accessSet (order:=order) c J)
        (S.state (classicalFormationPurified (F:=F) (Z:=Z) d) c.val)) id

/-- One unrestricted physical channel on the declared accessible subset,
recovering the actual quantum diary entangled with Ref; E_F stays inaccessible.
This is not existence in a finite native-code list or a circuit-depth bound. -/
def CoherentTarget (S : LegalSchedule order) (c : EvaporationClock n) (b : ℕ) : Prop :=
  ∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧ J.card≤b ∧
    CoherentRecovery (referenceAccess (coherentScheduleState S c J))

/-- Missing interior-wire allowance, in natural-number wire counts. -/
def descriptiveResidual (S : LegalSchedule order) (c : EvaporationClock n) (b : ℕ) : ℕ :=
  descriptiveBudget S c-b

/-- Operational CLASSICAL interior shortage; no coherent identification. -/
def classicalResidual (S : LegalSchedule order) (c : EvaporationClock n) (b : ℕ) : ℕ :=
  operationalBudget S c-b

/-- Exact coherent interior shortage, independent of decoder implementation
resources and any tolerance-indexed approximate fidelity optimum. -/
def coherentResidual (S : LegalSchedule order) (c : EvaporationClock n) (b : ℕ) : ℕ :=
  coherentBudget S c-b

/-- Both-direction at-most-budget translation on actual sources. At-most
budgets above the remaining interior size are allowed; no fictitious subset
of cardinality b is asserted. Minimum attainment supplies the witnesses. -/
theorem targets_iff_minima (S : LegalSchedule order) (c : EvaporationClock n) (b : ℕ) :
    (DescriptiveTarget S c b ↔ descriptiveBudget S c≤b) ∧
    (ClassicalTarget S c b ↔ operationalBudget S c≤b) ∧
    (CoherentTarget S c b ↔ coherentBudget S c≤b) := by
  refine ⟨?_,?_,?_⟩
  · constructor
    · rintro ⟨J,hJ,hb,hs⟩
      exact (descriptiveBudget_le S c ⟨J,hJ,rfl,hs⟩).trans hb
    · intro hb
      obtain ⟨J,hJ,hcard,hs⟩ := descriptiveBudget_spec S c
      exact ⟨J,hJ,by omega,hs⟩
  · constructor
    · rintro ⟨J,hJ,hb,hs⟩
      exact (operationalBudget_le S c ⟨J,hJ,rfl,(classical_source_iff S c J).mp hs⟩).trans hb
    · intro hb
      obtain ⟨J,hJ,hcard,hs⟩ := operationalBudget_spec S c
      exact ⟨J,hJ,by omega,(classical_source_iff S c J).mpr hs⟩
  · constructor
    · rintro ⟨J,hJ,hb,hs⟩
      exact (coherentBudget_le S c
        ⟨J,hJ,rfl,(coherent_schedule_decoupled_iff_recovery S c J).mpr hs⟩).trans hb
    · intro hb
      obtain ⟨J,hJ,hcard,hs⟩ := coherentBudget_spec S c
      exact ⟨J,hJ,by omega,(coherent_schedule_decoupled_iff_recovery S c J).mp hs⟩

/-- The three zero conventions match three independently stated actual
recovery targets, componentwise and in both directions. -/
theorem residual_zero_iff_targets (S : LegalSchedule order) (c : EvaporationClock n) (b : ℕ) :
    (descriptiveResidual S c b=0 ↔ DescriptiveTarget S c b) ∧
    (classicalResidual S c b=0 ↔ ClassicalTarget S c b) ∧
    (coherentResidual S c b=0 ↔ CoherentTarget S c b) := by
  have ht := targets_iff_minima S c b
  exact ⟨(Nat.sub_eq_zero_iff_le).trans ht.1.symm,
    (Nat.sub_eq_zero_iff_le).trans ht.2.1.symm,
    (Nat.sub_eq_zero_iff_le).trans ht.2.2.symm⟩

/-- Exact zero-interior existence boundaries on the three original-source
branches. Classical and coherent collapse times are deliberately distinct. -/
theorem zero_interior_boundaries (S : LegalSchedule order) (c : EvaporationClock n) :
    (DescriptiveTarget S c 0 ↔ descriptiveCollapseTime S≤c.val) ∧
    (ClassicalTarget S c 0 ↔ operationalCollapseTime S≤c.val) ∧
    (CoherentTarget S c 0 ↔ coherentCollapseTime S≤c.val) := by
  have ht := targets_iff_minima S c 0
  refine ⟨?_,?_,?_⟩
  · rw [ht.1]
    simpa only [Nat.le_zero] using descriptiveBudget_zero_iff_after_collapse S c
  · rw [ht.2.1]
    simpa only [Nat.le_zero] using operationalBudget_zero_iff_after_collapse S c
  · rw [ht.2.2]
    simpa only [Nat.le_zero] using coherentBudget_zero_iff_after_collapse S c

/-- Positive missing-interior counts occur exactly before the corresponding
boundary. The theorem imposes no equality of classical and coherent counts. -/
theorem positive_before_boundaries (S : LegalSchedule order) (c : EvaporationClock n) :
    (0<descriptiveResidual S c 0 ↔ c.val<descriptiveCollapseTime S) ∧
    (0<classicalResidual S c 0 ↔ c.val<operationalCollapseTime S) ∧
    (0<coherentResidual S c 0 ↔ c.val<coherentCollapseTime S) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    simp only [descriptiveResidual,classicalResidual,coherentResidual,Nat.sub_zero,
      Nat.pos_iff_ne_zero,ne_eq,descriptiveBudget_zero_iff_after_collapse,
      operationalBudget_zero_iff_after_collapse,coherentBudget_zero_iff_after_collapse,not_le]

/-- Direct semantic channel boundary on the actual radiation-only source.
Before it there is NO exact channel, regardless of native depth. This must
not be called an implementation 'over budget' conclusion. -/
theorem coherent_radiation_channel_boundary (S : LegalSchedule order) (c : EvaporationClock n) :
    (CoherentRecovery (referenceAccess (coherentScheduleState S c ∅)) ↔
      coherentCollapseTime S≤c.val) ∧
    (¬CoherentRecovery (referenceAccess (coherentScheduleState S c ∅)) ↔
      c.val<coherentCollapseTime S) := by
  have h : CoherentRecovery (referenceAccess (coherentScheduleState S c ∅)) ↔
      coherentCollapseTime S≤c.val :=
    ((coherent_schedule_decoupled_iff_recovery S c ∅).symm.trans
      (coherentBudget_zero_iff S c).symm).trans
        (coherentBudget_zero_iff_after_collapse S c)
  exact ⟨h,by simpa only [not_le] using not_congr h⟩

#print axioms averaged_measurement_iff
#print axioms classical_source_iff
#print axioms coherent_source_iff_uniform
#print axioms DescriptiveTarget
#print axioms ClassicalTarget
#print axioms CoherentTarget
#print axioms descriptiveResidual
#print axioms classicalResidual
#print axioms coherentResidual
#print axioms targets_iff_minima
#print axioms residual_zero_iff_targets
#print axioms zero_interior_boundaries
#print axioms positive_before_boundaries
#print axioms coherent_radiation_channel_boundary

end SixBirdsBH.Closure.Translation.Recovery
