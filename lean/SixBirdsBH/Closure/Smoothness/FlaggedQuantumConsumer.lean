import SixBirdsBH.Closure.Smoothness.FineBellQuantumReturn
import SixBirdsBH.Closure.Translation.Access
import SixBirdsBH.Closure.Translation.Smoothness

/-! Quantum consumer of an ACTUAL completed, flag-bearing filter output.

The source and filter are arbitrary actual densities/instruments, not the old
I4/4 source point. The two success bits are read from the complete filter
history. The literal causal fine Bell instrument is then applied on AB.
All failure/NO branches, the full history and arbitrary untouched Ref survive.
Only an explicitly named final marginal discards them. No desired AB fidelity
is a constructor field. Physical source/clock/ownership and resource guards
remain prerequisites to identifying this experiment with an original consumer.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Access
attribute [local instance] Classical.propDecidable

abbrev AB := Qubit × Qubit
abbrev Flags := Bool × Bool

/-- The accepted fine instrument, with its fine Bell label hidden as a
Kraus index. Its NO branch is not the original binary Lüders NO branch. -/
abbrev fine := FineBellQuantumReturn.fine

section Reference
variable {R : Type*} [Fintype R] [DecidableEq R]

def bellEffect (R : Type*) [Fintype R] [DecidableEq R] : CMatrix (R × AB) (R × AB) :=
  (1 : CMatrix R R) ⊗ₖ (bellDensity Qubit).matrix

private theorem bellEffect_positive : (bellEffect R).PosSemidef :=
  Matrix.PosSemidef.kronecker Matrix.PosSemidef.one (bellDensity Qubit).positive

private theorem bellEffect_square : bellEffect R * bellEffect R = bellEffect R := by
  simpa only [referencePOVM, binary_bell_true_effect, bellEffect] using
    reference_povm_projective (R:=R) binaryBellPOVM binary_bell_projective true

/-- Actual fine YES branch on an arbitrary complex matrix, including
off-diagonal reference blocks. There is no normalization or support premise. -/
theorem fine_yes_reference_branch (X : CMatrix (R × AB) (R × AB)) :
    (fine.withReference R).branch true X = bellEffect R * X * bellEffect R := by
  change (∑ r : AB,
    ((1 : CMatrix R R) ⊗ₖ FineBellQuantumReturn.fineOp true r) * X *
      ((1 : CMatrix R R) ⊗ₖ FineBellQuantumReturn.fineOp true r)ᴴ) = _
  have term (r : AB) :
      ((1 : CMatrix R R) ⊗ₖ FineBellQuantumReturn.fineOp true r) * X *
        ((1 : CMatrix R R) ⊗ₖ FineBellQuantumReturn.fineOp true r)ᴴ =
      if r = (0,0) then bellEffect R * X * bellEffect R else 0 := by
    by_cases h : r = (0,0)
    · subst r
      simp [FineBellQuantumReturn.fineOp, bellEffect, bell_zero_effect,
        Matrix.conjTranspose_kronecker, (bellDensity Qubit).positive.isHermitian.eq]
    · simp [FineBellQuantumReturn.fineOp, h, Matrix.kronecker_zero]
  simp_rw [term]
  simp

def weightedBell (X : CMatrix (R × AB) (R × AB)) : ℝ :=
  (Matrix.trace (bellEffect R * X)).re

theorem weightedBell_nonneg (X : CMatrix (R × AB) (R × AB))
    (hX : X.PosSemidef) : 0 ≤ weightedBell X :=
  positive_trace_pairing _ _ bellEffect_positive hX

/-- YES contributes its entire unnormalized Born mass to AB Bell overlap.
This is derived from the actual Kraus branch, not assumed as a fidelity. -/
theorem fine_yes_Bell_mass (X : CMatrix (R × AB) (R × AB)) :
    weightedBell ((fine.withReference R).branch true X) =
      (Matrix.trace ((fine.withReference R).branch true X)).re := by
  rw [fine_yes_reference_branch]
  unfold weightedBell
  simp only [← Matrix.mul_assoc, bellEffect_square]

theorem fine_yes_effect (X : CMatrix (R × AB) (R × AB)) :
    (Matrix.trace ((fine.withReference R).branch true X)).re = weightedBell X := by
  rw [fine_yes_reference_branch, Matrix.trace_mul_cycle, bellEffect_square]
  rfl

theorem weightedBell_marginal (rho : Density (R × AB)) :
    weightedBell rho.matrix = bellOverlap (localMarginal rho) := by
  exact congrArg Complex.re (right_effect_trace (bellDensity Qubit).matrix rho)

end Reference

section Filter
variable {I R Ω K : Type*}
  [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
  [Fintype Ω] [DecidableEq Ω] [Fintype K]

/-- Actual complete filter followed by the literal fine instrument. The
entire inaccessible Ref is an identity spectator in BOTH operations. -/
def experiment (F : Instrument I AB Ω K) (R : Type*) [Fintype R] [DecidableEq R] :
    Instrument (R × I) (R × AB) (Ω × Bool) (K × AB) :=
  (F.withReference R).comp (fine.withReference R)

def flaggedOutput (F : Instrument I AB Ω K) (rho : Density (R × I)) :
    Density ((Ω × Bool) × (R × AB)) :=
  (experiment F R).recorded.apply rho

/-- Deliberately discard records and then Ref; failures are still summed.
This is the retained AB output AFTER the causal fine instrument. -/
def pairOutput (F : Instrument I AB Ω K) (rho : Density (R × I)) : Density AB :=
  localMarginal ((experiment F R).forget.apply rho)

/-- Actual unconditional BOTH-success and fine-Bell-YES probability.
Every other history remains in experiment/flaggedOutput with its actual mass. -/
def completedYES (F : Instrument I AB Ω K) (successA successB : Ω → Bool)
    (rho : Density (R × I)) : ℝ :=
  ∑ s : Ω, if successA s && successB s then
    (experiment F R).probability (s,true) rho else 0

/-- Full selective record/reference/AB return; arbitrary complex reference
blocks and zero branches are included, not just outcome frequencies. -/
theorem flagged_output_entry (F : Instrument I AB Ω K) (rho : Density (R × I))
    (s t : Ω) (b c : Bool) (r q : R) (a d : AB) :
    (flaggedOutput F rho).matrix ((s,b),(r,a)) ((t,c),(q,d)) =
      if (s,b)=(t,c) then
        ((fine.withReference R).branch b ((F.withReference R).branch s rho.matrix))
          (r,a) (q,d) else 0 := by
  rw [flaggedOutput, Instrument.recorded_entry, experiment, Instrument.comp_branch]

/-- The actual source effect returned by each YES branch is I_Ref tensor
P0 on that filter branch. No postselected density or target overlap is input. -/
theorem completed_yes_effect_return (F : Instrument I AB Ω K)
    (rho : Density (R × I)) (s : Ω) :
    (experiment F R).probability (s,true) rho =
      weightedBell ((F.withReference R).branch s rho.matrix) := by
  rw [Instrument.probability, experiment, Instrument.comp_branch, fine_yes_effect]

theorem completed_yes_Bell_mass (F : Instrument I AB Ω K)
    (rho : Density (R × I)) (s : Ω) :
    weightedBell ((experiment F R).branch (s,true) rho.matrix) =
      (experiment F R).probability (s,true) rho := by
  rw [Instrument.probability, experiment, Instrument.comp_branch]
  exact fine_yes_Bell_mass _

theorem pair_output_Bell_sum (F : Instrument I AB Ω K) (rho : Density (R × I)) :
    bellOverlap (pairOutput F rho) =
      ∑ s : Ω, ∑ b : Bool,
        weightedBell ((experiment F R).branch (s,b) rho.matrix) := by
  rw [pairOutput, ← weightedBell_marginal]
  change weightedBell (krausMap (experiment F R).forget.op rho.matrix) = _
  rw [← Instrument.branch_sum]
  simp only [weightedBell, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
    Fintype.sum_prod_type]

/-- Source-independent inequality on the actual postinstrument AB density.
Discarded flag alternatives and fine NO branches have nonnegative overlap;
in particular no failure outcome is renormalized away. -/
theorem completedYES_le_retained_overlap (F : Instrument I AB Ω K)
    (successA successB : Ω → Bool) (rho : Density (R × I)) :
    completedYES F successA successB rho ≤ bellOverlap (pairOutput F rho) := by
  rw [pair_output_Bell_sum]
  unfold completedYES
  apply Finset.sum_le_sum
  intro s _
  split_ifs
  · rw [← completed_yes_Bell_mass]
    exact Finset.single_le_sum
      (fun b _ => weightedBell_nonneg _ ((experiment F R).branch_positive (s,b) rho))
      (Finset.mem_univ true)
  · exact Finset.sum_nonneg
      (fun b _ => weightedBell_nonneg _ ((experiment F R).branch_positive (s,b) rho))

/-- Group ONLY classical record and untouched Ref; no quantum wire is
renamed, installed, or copied by this associativity chart. -/
def fullSource (F : Instrument I AB Ω K) (rho : Density (R × I)) :
    Density (((Ω × Bool) × R) × AB) :=
  (flaggedOutput F rho).reindex (Equiv.prodAssoc (Ω × Bool) R AB).symm

theorem full_source_pair_return (F : Instrument I AB Ω K) (rho : Density (R × I)) :
    localMarginal (fullSource F rho) = pairOutput F rho := by
  apply density_ext
  ext a d
  change (∑ p : (Ω × Bool) × R,
    (flaggedOutput F rho).matrix (p.1,(p.2,a)) (p.1,(p.2,d))) =
      ∑ r : R, ((experiment F R).forget.apply rho).matrix (r,a) (r,d)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  exact congrArg (fun sigma : Density (R × AB) => sigma.matrix (r,a) (r,d))
    ((experiment F R).forget_record rho)

end Filter

section LiteralFlags
variable {Ω R : Type*} [Fintype Ω] [DecidableEq Ω]
  [Fintype R] [DecidableEq R]

/-- Literal complete readout of pre-existing filter flags, retaining their
record and the SAME AB. It does not prepare a success state. An actual
classical flag source is unchanged except for this explicit factor transfer. -/
def flagReadout (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    Instrument (Ω × AB) AB Ω Unit where
  op s _ a p := if p=(s,a) then 1 else 0
  complete := by
    ext i j
    have hc : (∑ p : Ω × AB,
        (if i=p then (1 : ℂ) else 0)*(if j=p then 1 else 0)) =
          if i=j then 1 else 0 := by
      by_cases he : i=j
      · subst j
        simp [ite_mul, mul_ite]
      · simp [ite_mul, mul_ite, he, Ne.symm he]
    simpa only [Matrix.sum_apply, Fintype.sum_unique, Matrix.mul_apply,
      Matrix.conjTranspose_apply, apply_ite, star_one, star_zero, Matrix.one_apply,
      Fintype.sum_prod_type] using hc

/-- Off-diagonal Ref/AB entries of the actual flag readout, including every
failure flag. Off-diagonal FLAGS are measured, not assumed to be spectators. -/
theorem flag_reference_branch_entry (s : Ω)
    (X : CMatrix (R × (Ω × AB)) (R × (Ω × AB)))
    (r q : R) (a d : AB) :
    ((flagReadout Ω).withReference R).branch s X (r,a) (q,d) =
      X (r,(s,a)) (q,(s,d)) := by
  simp [flagReadout, Instrument.withReference, Instrument.branch, krausMap,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type, apply_ite, ite_mul, mul_ite]

/-- Direct specialization to the ACTUAL finite flag-bearing completed-filter
source. This permits arbitrary Ref and arbitrary actual AB/flag densities,
rather than identifying them with the original I4/4 source. -/
theorem flagged_source_overlap (rho : Density (R × (Flags × AB))) :
    completedYES (flagReadout Flags) Prod.fst Prod.snd rho ≤
      bellOverlap (pairOutput (flagReadout Flags) rho) :=
  completedYES_le_retained_overlap _ _ _ _

/-- The source effect in flag order (successA,successB,A,B): Pi_11 tensor
P0. This is the actual unconditional completed YES effect, not a fidelity
certificate assigned to an unspecified state. -/
theorem flagged_source_effect (rho : Density (R × (Flags × AB))) :
    completedYES (flagReadout Flags) Prod.fst Prod.snd rho =
      (Matrix.trace (((1 : CMatrix R R) ⊗ₖ
        ((basisState ((true,true) : Flags)).matrix ⊗ₖ (bellDensity Qubit).matrix)) *
          rho.matrix)).re := by
  unfold completedYES
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_and,
    Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    if_false, if_true, zero_add, add_zero]
  rw [completed_yes_effect_return]
  unfold weightedBell bellEffect
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [flag_reference_branch_entry]
  simp [Matrix.kronecker_apply, Matrix.one_apply, basisState, Density.pure,
    Matrix.vecMulVec, Fintype.sum_prod_type, Fintype.sum_bool,
    apply_ite, ite_mul, mul_ite, Finset.mul_sum, Finset.sum_mul]

end LiteralFlags

section JointCarrier
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Retain J and the same A,B, discarding C only. J may contain all filter
flags, the Bell record and arbitrary inaccessible references. -/
def jointABChart (J : Type*) : (J × ThreeQubits) ≃ ((J × AB) × Qubit) where
  toFun p := ((p.1,(p.2.1,p.2.2.1)),p.2.2.2)
  invFun p := (p.1.1,(p.1.2.1,(p.1.2.2,p.2)))
  left_inv _ := rfl
  right_inv _ := rfl

def jointABPort (omega : Density (J × ThreeQubits)) : Density (J × AB) :=
  (omega.reindex (jointABChart J)).marginalRight

/-- The AB returned by the full quantum port is exactly the AB used in
accepted monogamy, with the SAME B as exteriorView's BC. -/
theorem joint_AB_physical_return (omega : Density (J × ThreeQubits)) :
    infallView (localMarginal omega) = localMarginal (jointABPort omega) := by
  apply density_ext
  ext a d
  change (∑ c : Qubit, ∑ j : J,
    omega.matrix (j,(a.1,(a.2,c))) (j,(d.1,(d.2,c)))) =
      ∑ j : J, ∑ c : Qubit,
        omega.matrix (j,(a.1,(a.2,c))) (j,(d.1,(d.2,c)))
  exact Finset.sum_comm

end JointCarrier

section Consumer
variable {I R Ω K : Type*}
  [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
  [Fintype Ω] [DecidableEq Ω] [Fintype K]

theorem exact_margin :
    (1199 / 1620 : ℝ) - 1/25 = 7/10 + 1/8100 := by norm_num

/-- Robust version stated ONLY in the two actual Bell-projector
probabilities. It installs no trace-distance or resource-error theorem. -/
theorem matching_probability_errors (F : Instrument I AB Ω K)
    (successA successB : Ω → Bool) (rho : Density (R × I))
    {J : Type*} [Fintype J] [DecidableEq J]
    (omega : Density (J × ThreeQubits)) (errorAB errorBC : ℝ)
    (hy : (1199/1620 : ℝ)-1/25 < completedYES F successA successB rho)
    (hAB : bellOverlap (pairOutput F rho)-errorAB ≤
      bellOverlap (infallView (localMarginal omega)))
    (hBC : (4/5 : ℝ)-errorBC ≤ bellOverlap (exteriorView (localMarginal omega))) :
    (1/8100 : ℝ) < errorAB+errorBC := by
  have hl := completedYES_le_retained_overlap F successA successB rho
  have hm := marginal_monogamy (localMarginal omega)
  rw [exact_margin] at hy
  linarith

/-- Even the weaker AB MARGINAL return is impossible. Consequently hiding
or coarsening any extra filter/fine record cannot evade the obstruction.
The carrier's B is literally shared between infallView and exteriorView. -/
theorem no_joint_pair_port (F : Instrument I AB Ω K)
    (successA successB : Ω → Bool) (rho : Density (R × I))
    {J : Type*} [Fintype J] [DecidableEq J]
    (omega : Density (J × ThreeQubits))
    (hy : (1199/1620 : ℝ)-1/25 < completedYES F successA successB rho) :
    ¬ (infallView (localMarginal omega) = pairOutput F rho ∧
      (4/5 : ℝ) ≤ bellOverlap (exteriorView (localMarginal omega))) := by
  rintro ⟨hAB,hBC⟩
  have he := matching_probability_errors F successA successB rho omega 0 0 hy
    (by simpa only [sub_zero, hAB] using le_refl (bellOverlap (pairOutput F rho)))
    (by simpa only [sub_zero] using hBC)
  norm_num at he

/-- No joint quantum carrier returns the ACTUAL full flag/Ref/AB output
and a same-B BC overlap at least 4/5 at this actual completed YES margin.
The accepted all-density 3/2 theorem is consumed, not reproved. -/
theorem no_joint_quantum_carrier (F : Instrument I AB Ω K)
    (successA successB : Ω → Bool) (rho : Density (R × I))
    (hy : (1199/1620 : ℝ)-1/25 < completedYES F successA successB rho) :
    ¬ ∃ omega : Density (((Ω × Bool) × R) × ThreeQubits),
      jointABPort omega = fullSource F rho ∧
        (4/5 : ℝ) ≤ bellOverlap (exteriorView (localMarginal omega)) := by
  rintro ⟨omega, hAB, hBC⟩
  have hp : infallView (localMarginal omega) = pairOutput F rho := by
    rw [joint_AB_physical_return, hAB, full_source_pair_return]
  exact no_joint_pair_port F successA successB rho omega hy ⟨hp,hBC⟩

/-- Direct actual-source consumer for the two finite completed filter flags.
The actual source margin and full chronology are not identified with the old
original source by this specialization. -/
theorem no_joint_flagged_source (rho : Density (R × (Flags × AB)))
    (hy : (1199/1620 : ℝ)-1/25 <
      completedYES (flagReadout Flags) Prod.fst Prod.snd rho) :
    ¬ ∃ omega : Density (((Flags × Bool) × R) × ThreeQubits),
      jointABPort omega = fullSource (flagReadout Flags) rho ∧
        (4/5 : ℝ) ≤ bellOverlap (exteriorView (localMarginal omega)) :=
  no_joint_quantum_carrier _ _ _ _ hy

/-- Any complete actual channel returning those ports is a joint density,
so neither hidden Kraus freedom nor an extra input reference evades the bound. -/
theorem no_joint_channel {T L : Type*} [Fintype T] [DecidableEq T] [Fintype L]
    (M : KrausFamily T (((Ω × Bool) × R) × ThreeQubits) L) (input : Density T)
    (F : Instrument I AB Ω K) (successA successB : Ω → Bool)
    (rho : Density (R × I))
    (hy : (1199/1620 : ℝ)-1/25 < completedYES F successA successB rho) :
    ¬ (jointABPort (M.apply input) = fullSource F rho ∧
      (4/5 : ℝ) ≤ bellOverlap (exteriorView (localMarginal (M.apply input)))) := by
  intro h
  exact no_joint_quantum_carrier F successA successB rho hy ⟨M.apply input,h⟩

end Consumer

end SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer

#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.fine_yes_reference_branch
#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.fine_yes_Bell_mass
#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.flagged_output_entry
#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.completed_yes_effect_return
#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.completedYES_le_retained_overlap
#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.full_source_pair_return
#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.flagReadout
#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.flag_reference_branch_entry
#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.flagged_source_effect
#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.flagged_source_overlap
#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.joint_AB_physical_return
#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.matching_probability_errors
#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.no_joint_pair_port
#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.no_joint_quantum_carrier
#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.no_joint_flagged_source
#print axioms SixBirdsBH.Closure.Smoothness.FlaggedQuantumConsumer.no_joint_channel
