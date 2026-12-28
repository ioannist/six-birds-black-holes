import SixBirdsBH.Limits.NativeRoundedSaturation
import SixBirdsBH.Information.FiniteMarkovHost
import SixBirdsBH.Prediction.EntropyConditional.Rows

/-!
Original hiddenness rows for ONE FIXED native history. The classical prior
is uniform on all diary/formation flags; the quantum prior is uniform on
formation flags. Entropies are conditioned catalogue entropies, not entropies
of formation-averaged densities and not the E_F operational recovery test.

The finite readout is the actual nearest-up grid of width 1/j, with its clock
tag. The host has the original deterministic absorbing successor. Same-bin
premises below concern the actual two scalar readouts; they are sufficient
source conditions, not a proved concentration theorem or milestone closure.
-/

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Limits.Hiddenness.NativeRows
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Information SixBirdsBH.Prediction
open SixBirdsBH.Prediction.EntropyConditional
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeSaturationTime
open SixBirdsBH.Limits.NativeRoundedSaturation SixBirdsBH.Limits.NativeNearestGrid

abbrev Macro (N j : ℕ) := EvaporationClock N × Fin (N*j+1)
abbrev ClassicalCatalog (D F : Type*) := (D → Bool) × (F → Bool)

private def readout {N j : ℕ} {Λ : Type*}
    (idx : EvaporationClock N → Λ → Fin (N*j+1))
    (x : EvaporationClock N × Λ) : Macro N j := (x.1,idx x.1 x.2)

private theorem push_point_of_supported_constant {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq Y]
    (μ : FiniteLaw X) (q : X → Y) (y : Y)
    (h : ∀ x, 0 < μ.mass x → q x=y) : μ.push q = FiniteLaw.point y := by
  apply FiniteLaw.ext
  intro z
  change (∑ x, if q x=z then μ.mass x else 0) = if z=y then 1 else 0
  calc
    _ = ∑ x, if z=y then μ.mass x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : μ.mass x=0
      · simp [hx]
      · have hq := h x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx))
        simp [hq, eq_comm]
    _ = _ := by by_cases hz : z=y <;> simp [hz, μ.total]

private theorem constant_bins_return {N j : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (μ : FiniteLaw Λ) (idx : EvaporationClock N → Λ → Fin (N*j+1))
    (c : EvaporationClock N) (a b : Fin (N*j+1))
    (hc : ∀ l, idx c l=a) (hn : ∀ l, idx (nextClock c) l=b) :
    (μ.atClock c).push (readout idx) = FiniteLaw.point (c,a) ∧
    (μ.atClock c).push (fun x => (readout idx x,readout idx (scheduleMicroNext x))) =
      FiniteLaw.point ((c,a),(nextClock c,b)) ∧
    (μ.atClock c).conditional (readout idx)
      (fun x => FiniteLaw.point (readout idx (scheduleMicroNext x))) (c,a) =
        FiniteLaw.point (nextClock c,b) ∧
    intrinsicDeficit (μ.atClock c) (readout idx)
      (fun x => FiniteLaw.point (readout idx (scheduleMicroNext x))) = 0 := by
  have hcur (x : EvaporationClock N × Λ) (hx : 0 < (μ.atClock c).mass x) :
      readout idx x=(c,a) := by
    rcases x with ⟨t,l⟩
    have ht := μ.atClock_support c (t,l) hx
    change t=c at ht
    subst t
    exact Prod.ext rfl (hc l)
  have hnext (x : EvaporationClock N × Λ) (hx : 0 < (μ.atClock c).mass x) :
      readout idx (scheduleMicroNext x)=(nextClock c,b) := by
    rcases x with ⟨t,l⟩
    have ht := μ.atClock_support c (t,l) hx
    change t=c at ht
    subst t
    exact Prod.ext rfl (hn l)
  have hcurrent := push_point_of_supported_constant (μ.atClock c) (readout idx) (c,a) hcur
  have hjoint := push_point_of_supported_constant (μ.atClock c)
    (fun x => (readout idx x,readout idx (scheduleMicroNext x)))
    ((c,a),(nextClock c,b)) (fun x hx => Prod.ext (hcur x hx) (hnext x hx))
  have hrow : (μ.atClock c).conditional (readout idx)
      (fun x => FiniteLaw.point (readout idx (scheduleMicroNext x))) (c,a) =
        FiniteLaw.point (nextClock c,b) := by
    apply FiniteLaw.ext
    intro z
    have hd := actual_joint_disintegration (μ.atClock c) (readout idx)
      (fun x => readout idx (scheduleMicroNext x)) (c,a) z
    change ((μ.atClock c).push
        (fun x => (readout idx x,readout idx (scheduleMicroNext x)))).mass ((c,a),z) =
      ((μ.atClock c).push (readout idx)).mass (c,a) *
        ((μ.atClock c).conditional (readout idx)
          (fun x => FiniteLaw.point (readout idx (scheduleMicroNext x))) (c,a)).mass z at hd
    rw [hjoint,hcurrent] at hd
    simpa [FiniteLaw.point] using hd.symm
  refine ⟨hcurrent,hjoint,hrow,?_⟩
  apply (intrinsicDeficit_zero_iff _ _ _).mpr
  intro x hx
  rw [hnext x hx, hcur x hx, hrow]

private theorem terminal_intrinsic_zero {N j : ℕ} {Λ : Type*}
    [Fintype Λ] [DecidableEq Λ] (μ : FiniteLaw Λ)
    (idx : EvaporationClock N → Λ → Fin (N*j+1)) :
    intrinsicDeficit (μ.atClock (terminalClock N)) (readout idx)
      (fun x => FiniteLaw.point (readout idx (scheduleMicroNext x))) = 0 := by
  apply (intrinsicDeficit_zero_iff_fiber_constant _ _ _).mpr
  intro x y hx hy he
  have hxt := μ.atClock_support (terminalClock N) x hx
  have hyt := μ.atClock_support (terminalClock N) y hy
  have hxn : scheduleMicroNext x=x := by
    rcases x with ⟨c,l⟩
    change c=terminalClock N at hxt
    subst c
    exact scheduleMicroNext_terminal l
  have hyn : scheduleMicroNext y=y := by
    rcases y with ⟨c,l⟩
    change c=terminalClock N at hyt
    subst c
    exact scheduleMicroNext_terminal l
  rw [hxn,hyn,he]

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Nonempty (ClassicalWires D F Z)] {n : ℕ}

def classicalPrior : FiniteLaw (ClassicalCatalog D F) := FiniteLaw.uniform _
def quantumPrior : FiniteLaw (F → Bool) := FiniteLaw.uniform _

def classicalIndex (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (c : EvaporationClock (n+1)) (l : ClassicalCatalog D F) :
    Fin ((n+1)*j+1) :=
  roundedIndex j hj order h (classicalScheduleInitial (Z:=Z) l.1 l.2).marginalRight c

def quantumIndex (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (c : EvaporationClock (n+1)) (f : F → Bool) :
    Fin ((n+1)*j+1) :=
  roundedIndex j hj order h (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight c

def classicalLens (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) :
    EvaporationClock (n+1) × ClassicalCatalog D F → Macro (n+1) j :=
  readout (classicalIndex j hj order h)

def quantumLens (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) :
    EvaporationClock (n+1) × (F → Bool) → Macro (n+1) j :=
  readout (quantumIndex j hj order h)

def classicalLaw (c : EvaporationClock (n+1)) := (classicalPrior (D:=D) (F:=F)).atClock c
def quantumLaw (c : EvaporationClock (n+1)) := (quantumPrior (F:=F)).atClock c

/-- Original deterministic absorbing host kernels, with the catalogue member fixed. -/
def classicalKernel : (EvaporationClock (n+1) × ClassicalCatalog D F) →
    FiniteLaw (EvaporationClock (n+1) × ClassicalCatalog D F) := scheduleMicroKernel
def quantumKernel : (EvaporationClock (n+1) × (F → Bool)) →
    FiniteLaw (EvaporationClock (n+1) × (F → Bool)) := scheduleMicroKernel

theorem one_step_future {Λ Y : Type*} [Fintype Λ] [DecidableEq Λ]
    [Fintype Y] [DecidableEq Y] (q : EvaporationClock (n+1) × Λ → Y)
    (x : EvaporationClock (n+1) × Λ) :
    futureReadout (scheduleMicroKernel (n:=n+1) (L:=Λ)) q 1 x =
      FiniteLaw.point (q (scheduleMicroNext x)) := by
  apply FiniteLaw.ext
  intro z
  simp [futureReadout, kernelPower, scheduleMicroKernel, FiniteLaw.push,
    FiniteLaw.mixture, FiniteLaw.point]
  rw [Finset.sum_eq_single (scheduleMicroNext x)]
  · simp [eq_comm]
  · intro y _ hy
    simp [hy]
  · intro hx
    exact (hx (Finset.mem_univ _)).elim

section FixedHistory
variable (j : ℕ) (hj : 0 < j) (order : ClassicalWires D F Z ≃ Fin (n+1))
  {L : ℕ} {depth : Fin n → ℕ} (h : NativeHistory order L depth)

def classicalFuture (x : EvaporationClock (n+1) × ClassicalCatalog D F) :=
  FiniteLaw.point (classicalLens j hj order h (scheduleMicroNext x))
def quantumFuture (x : EvaporationClock (n+1) × (F → Bool)) :=
  FiniteLaw.point (quantumLens j hj order h (scheduleMicroNext x))

theorem classicalFuture_markov (x : EvaporationClock (n+1) × ClassicalCatalog D F) :
    classicalFuture j hj order h x = futureReadout classicalKernel (classicalLens j hj order h) 1 x :=
  (one_step_future _ _).symm

theorem quantumFuture_markov (x : EvaporationClock (n+1) × (F → Bool)) :
    quantumFuture j hj order h x = futureReadout quantumKernel (quantumLens j hj order h) 1 x :=
  (one_step_future _ _).symm

def classicalCurrentLaw (c : EvaporationClock (n+1)) :=
  (classicalLaw (D:=D) (F:=F) c).push (classicalLens j hj order h)
def quantumCurrentLaw (c : EvaporationClock (n+1)) :=
  (quantumLaw (F:=F) c).push (quantumLens j hj order h)

def classicalTwoTimeLaw (c : EvaporationClock (n+1)) :=
  trueJoint (classicalLaw (D:=D) (F:=F) c) (classicalLens j hj order h)
    (fun x => classicalLens j hj order h (scheduleMicroNext x))
def quantumTwoTimeLaw (c : EvaporationClock (n+1)) :=
  trueJoint (quantumLaw (F:=F) c) (quantumLens j hj order h)
    (fun x => quantumLens j hj order h (scheduleMicroNext x))

/-- Total Bayes rows: unsupported rows keep the existing prior fallback. -/
def classicalRow (c : EvaporationClock (n+1)) :=
  trueRow (classicalLaw (D:=D) (F:=F) c) (classicalLens j hj order h)
    (fun x => classicalLens j hj order h (scheduleMicroNext x))
def quantumRow (c : EvaporationClock (n+1)) :=
  trueRow (quantumLaw (F:=F) c) (quantumLens j hj order h)
    (fun x => quantumLens j hj order h (scheduleMicroNext x))

def classicalCD (c : EvaporationClock (n+1)) : ℝ≥0∞ :=
  intrinsicDeficit (classicalLaw (D:=D) (F:=F) c) (classicalLens j hj order h) (classicalFuture j hj order h)
def quantumCD (c : EvaporationClock (n+1)) : ℝ≥0∞ :=
  intrinsicDeficit (quantumLaw (F:=F) c) (quantumLens j hj order h) (quantumFuture j hj order h)

theorem classical_joint_disintegration (c : EvaporationClock (n+1))
    (y z : Macro (n+1) j) :
    (classicalTwoTimeLaw j hj order h c).mass (y,z) =
      (classicalCurrentLaw j hj order h c).mass y *
        (classicalRow j hj order h c y).mass z :=
  actual_joint_disintegration _ _ _ y z

theorem quantum_joint_disintegration (c : EvaporationClock (n+1))
    (y z : Macro (n+1) j) :
    (quantumTwoTimeLaw j hj order h c).mass (y,z) =
      (quantumCurrentLaw j hj order h c).mass y *
        (quantumRow j hj order h c y).mass z :=
  actual_joint_disintegration _ _ _ y z

/-- The actual original current law, two-time law, supported conditional row,
and zero KL deficit are all derived from the two actual grid-bin conditions. -/
theorem classical_same_bins_return (c : EvaporationClock (n+1)) (a b : Fin ((n+1)*j+1))
    (hc : ∀ l, classicalIndex j hj order h c l=a)
    (hn : ∀ l, classicalIndex j hj order h (nextClock c) l=b) :
    classicalCurrentLaw j hj order h c = FiniteLaw.point (c,a) ∧
    classicalTwoTimeLaw j hj order h c = FiniteLaw.point ((c,a),(nextClock c,b)) ∧
    classicalRow j hj order h c (c,a) = FiniteLaw.point (nextClock c,b) ∧
    classicalCD j hj order h c = 0 :=
  constant_bins_return (classicalPrior (D:=D) (F:=F)) (classicalIndex j hj order h) c a b hc hn

theorem quantum_same_bins_return (c : EvaporationClock (n+1)) (a b : Fin ((n+1)*j+1))
    (hc : ∀ f, quantumIndex j hj order h c f=a)
    (hn : ∀ f, quantumIndex j hj order h (nextClock c) f=b) :
    quantumCurrentLaw j hj order h c = FiniteLaw.point (c,a) ∧
    quantumTwoTimeLaw j hj order h c = FiniteLaw.point ((c,a),(nextClock c,b)) ∧
    quantumRow j hj order h c (c,a) = FiniteLaw.point (nextClock c,b) ∧
    quantumCD j hj order h c = 0 :=
  constant_bins_return (quantumPrior (F:=F)) (quantumIndex j hj order h) c a b hc hn

theorem classical_terminal_CD : classicalCD j hj order h (terminalClock (n+1)) = 0 :=
  terminal_intrinsic_zero (classicalPrior (D:=D) (F:=F)) (classicalIndex j hj order h)

theorem quantum_terminal_CD : quantumCD j hj order h (terminalClock (n+1)) = 0 :=
  terminal_intrinsic_zero (quantumPrior (F:=F)) (quantumIndex j hj order h)

/-- Exact original half-open scalar bin, including the upward midpoint tie. -/
theorem classical_bin_iff (c : EvaporationClock (n+1)) (l : ClassicalCatalog D F)
    (a : Fin ((n+1)*j+1)) : classicalIndex j hj order h c l=a ↔
    (a.val : ℝ)-1/2 ≤ (j : ℝ)*nativeEntropy order h
      (classicalScheduleInitial (Z:=Z) l.1 l.2).marginalRight c.val ∧
    (j : ℝ)*nativeEntropy order h
      (classicalScheduleInitial (Z:=Z) l.1 l.2).marginalRight c.val < (a.val : ℝ)+1/2 := by
  rw [Fin.ext_iff]
  exact nearestGridIndex_eq_iff j _ (renyiTwoBits_nonneg _) a.val

theorem quantum_bin_iff (c : EvaporationClock (n+1)) (f : F → Bool)
    (a : Fin ((n+1)*j+1)) : quantumIndex j hj order h c f=a ↔
    (a.val : ℝ)-1/2 ≤ (j : ℝ)*nativeEntropy order h
      (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight c.val ∧
    (j : ℝ)*nativeEntropy order h
      (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight c.val < (a.val : ℝ)+1/2 := by
  rw [Fin.ext_iff]
  exact nearestGridIndex_eq_iff j _ (renyiTwoBits_nonneg _) a.val

/-- A genuine predictive row split, not a diary-recovery split, certifies
strictly positive hiddenness for this fixed history and original prior. -/
theorem classical_split_positive (c : EvaporationClock (n+1))
    (l k : ClassicalCatalog D F)
    (hc : classicalIndex j hj order h c l = classicalIndex j hj order h c k)
    (hn : classicalIndex j hj order h (nextClock c) l ≠
      classicalIndex j hj order h (nextClock c) k) : 0 < classicalCD j hj order h c := by
  apply (deterministic_deficit_pos_iff_split_pair _ _ _).mpr
  refine ⟨(c,l),(c,k),?_,?_,Prod.ext rfl hc,?_⟩
  · simp [classicalLaw, classicalPrior, FiniteLaw.atClock_mass, FiniteLaw.uniform] <;> positivity
  · simp [classicalLaw, classicalPrior, FiniteLaw.atClock_mass, FiniteLaw.uniform] <;> positivity
  · intro he
    exact hn (congrArg Prod.snd he)

theorem quantum_split_positive (c : EvaporationClock (n+1))
    (f g : F → Bool)
    (hc : quantumIndex j hj order h c f = quantumIndex j hj order h c g)
    (hn : quantumIndex j hj order h (nextClock c) f ≠
      quantumIndex j hj order h (nextClock c) g) : 0 < quantumCD j hj order h c := by
  apply (deterministic_deficit_pos_iff_split_pair _ _ _).mpr
  refine ⟨(c,f),(c,g),?_,?_,Prod.ext rfl hc,?_⟩
  · simp [quantumLaw, quantumPrior, FiniteLaw.atClock_mass, FiniteLaw.uniform] <;> positivity
  · simp [quantumLaw, quantumPrior, FiniteLaw.atClock_mass, FiniteLaw.uniform] <;> positivity
  · intro he
    exact hn (congrArg Prod.snd he)

end FixedHistory

#print axioms Macro
#print axioms ClassicalCatalog
#print axioms classicalPrior
#print axioms quantumPrior
#print axioms classicalIndex
#print axioms quantumIndex
#print axioms classicalLens
#print axioms quantumLens
#print axioms classicalLaw
#print axioms quantumLaw
#print axioms classicalKernel
#print axioms quantumKernel
#print axioms one_step_future
#print axioms classicalFuture
#print axioms quantumFuture
#print axioms classicalFuture_markov
#print axioms quantumFuture_markov
#print axioms classicalCurrentLaw
#print axioms quantumCurrentLaw
#print axioms classicalTwoTimeLaw
#print axioms quantumTwoTimeLaw
#print axioms classicalRow
#print axioms quantumRow
#print axioms classicalCD
#print axioms quantumCD
#print axioms classical_joint_disintegration
#print axioms quantum_joint_disintegration
#print axioms classical_same_bins_return
#print axioms quantum_same_bins_return
#print axioms classical_terminal_CD
#print axioms quantum_terminal_CD
#print axioms classical_bin_iff
#print axioms quantum_bin_iff
#print axioms classical_split_positive
#print axioms quantum_split_positive

end SixBirdsBH.Limits.Hiddenness.NativeRows
