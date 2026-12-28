import SixBirdsBH.Decoding.PlacedGates
import SixBirdsBH.Recovery.CoherentAveraging
import SixBirdsBH.Decoding.QuantumCompiler

/-! Causal finite PlacedGate evaporation schedules. The source extension stores only literal gate words and active-hole support legality. Original Clifford schedules embed conservatively; full reference, formation and terminal inverse returns are proved. Adapted from the historical weak-noise source by Named; Root integration review.
Working source SHA256 15d3ba7fd69cfa7af6117ea84276165ad18d6dea621a9a195c2e9f3934e32a65. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Research.WeakNoisyOriginal
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Recovery SixBirdsBH.Prediction SixBirdsBH.Decoding

variable {P E : Type*} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] {n : ℕ} {order : P ≃ Fin n}

structure GateSchedule (order : P ≃ Fin n) where
  word : Fin n → List (PlacedGate P)
  active : ∀ t g, g ∈ word t → ∀ p ∈ g.support, t.val ≤ (order p).val

namespace GateSchedule

def compiled (S : GateSchedule order) : ℕ → List (PlacedGate P)
  | 0 => []
  | t+1 => if h : t<n then S.compiled t ++ S.word ⟨t,h⟩ else S.compiled t

def cumulative (S : GateSchedule order) (t : ℕ) := placedWordMatrix (S.compiled t)

theorem cumulative_isometry (S : GateSchedule order) (t : ℕ) :
    IsEncoding (S.cumulative t) := placedWord_isometry _

def state (S : GateSchedule order) (ρ : Density (Basis P × E)) (t : ℕ) :=
  ρ.encode (S.cumulative t ⊗ₖ (1 : CMatrix E E))
    (local_product_isometry _ _ (S.cumulative_isometry t) (by simp [IsEncoding]))

theorem compiled_absorbing (S : GateSchedule order) (t : ℕ) (ht : n≤t) :
    S.compiled t = S.compiled n := by
  induction t,ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => simpa [compiled,show ¬t<n by omega] using ih

theorem state_absorbing (S : GateSchedule order) (ρ : Density (Basis P × E))
    (t : ℕ) (ht : n≤t) : S.state ρ t = S.state ρ n := by
  apply density_ext
  simp only [state,Density.encode,cumulative,S.compiled_absorbing t ht]

theorem physical_support (S : GateSchedule order) (t : Fin n)
    (g : PlacedGate P) (hg : g∈S.word t) (p : P) (hp : (order p).val<t.val) :
    ¬g.touches p := by
  intro ht
  have hmem : p∈g.support := by
    cases g with
    | single gate q => simpa [PlacedGate.touches,PlacedGate.support] using ht
    | cx pair => simpa [PlacedGate.touches,PlacedGate.support] using ht
  exact Nat.not_le_of_lt hp (S.active t g hg p hmem)

theorem old_gate_support (g : CliffordGate P) :
    (ofCliffordGate g).support = g.support := by cases g <;> rfl

def ofClifford (S : LegalSchedule order) : GateSchedule order where
  word t := (S.compiledStep t).map ofCliffordGate
  active t g hg p hp := by
    change g∈(S.compiledStep t).map ofCliffordGate at hg
    obtain ⟨old,hold,hmap⟩ := List.mem_map.mp hg
    subst g
    rw [old_gate_support] at hp
    exact S.compiledStep_legal t old hold p hp

theorem ofClifford_compiled (S : LegalSchedule order) (t : ℕ) :
    (ofClifford S).compiled t = (S.compiled t).map ofCliffordGate := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [compiled,LegalSchedule.compiled]
    split <;> simp_all [ofClifford,List.map_append]

theorem ofClifford_cumulative (S : LegalSchedule order) (t : ℕ) :
    (ofClifford S).cumulative t = S.cumulative t := by
  rw [cumulative,ofClifford_compiled,ofCliffordWord_matrix,S.compiled_matrix]

/-- Conservative full joint-density equality, including arbitrary correlated
external E. No older Clifford invariant is inferred for the new T cases. -/
theorem ofClifford_state (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) (t : ℕ) :
    (ofClifford S).state ρ t = S.state ρ t := by
  apply density_ext
  simp only [state,LegalSchedule.state,Density.encode,ofClifford_cumulative]

def terminalJoint (S : GateSchedule order) (ρ : Density (Basis P × E)) :=
  (S.state ρ n).reindex (Equiv.prodComm _ _)

theorem terminal_reference_return (S : GateSchedule order) (ρ : Density (Basis P × E)) :
    S.terminalJoint ρ =
      ((isometryFamily (S.cumulative n) (S.cumulative_isometry n)).withReference E).apply
        (ρ.reindex (Equiv.prodComm _ _)) := by
  unfold terminalJoint state
  rw [density_reindex_encode,isometryFamily_reference]
  apply density_ext
  have h : relocate (Equiv.prodComm (Basis P) E)
      (S.cumulative n ⊗ₖ (1 : CMatrix E E)) = (1 : CMatrix E E) ⊗ₖ S.cumulative n := by
    ext ⟨e,p⟩ ⟨f,q⟩
    simp [relocate,Matrix.kronecker_apply,mul_comm]
  simp only [Density.encode,h]

theorem terminal_inverse_whole_joint (S : GateSchedule order) (ρ : Density (Basis P × E)) :
    ((multiProgram (gateInstructions (placedInverseWord (S.compiled n)))).forget.withReference E).apply
      (S.terminalJoint ρ) = ρ.reindex (Equiv.prodComm _ _) := by
  rw [terminal_reference_return]
  exact gate_inverse_full_reference _ _

end GateSchedule

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {physicalOrder : ClassicalWires D F Z ≃ Fin n}

def jointAt (S : GateSchedule physicalOrder) (clock : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :=
  (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) clock.val).reindex
    (coherentChart (accessSet (order:=physicalOrder) clock J))

theorem jointAt_pure (S : GateSchedule physicalOrder) (clock : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : HasPureKet (jointAt S clock J) := by
  classical
  exact (coherentInitial_pure.encode _ _).reindex _

theorem old_joint_return (S : LegalSchedule physicalOrder) (clock : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    jointAt (GateSchedule.ofClifford S) clock J = coherentScheduleState S clock J := by
  unfold jointAt coherentScheduleState
  rw [GateSchedule.ofClifford_state]

theorem old_access_return (S : LegalSchedule physicalOrder) (clock : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    referenceAccess (jointAt (GateSchedule.ofClifford S) clock J) =
      referenceAccess (coherentScheduleState S clock J) := by rw [old_joint_return]

/-- The original formation averaging theorem needs unitarity and an untouched
E_F, not Clifford flatness. This extends that actual proof without importing
any source-specific recovery or desired density as a hypothesis. -/
theorem state_trace_formation (S : GateSchedule physicalOrder) (t : ℕ) :
    ((S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) t).reindex
      unpackCoherentEnvironment).marginalRight =
      S.state (coherentAveragedInitial (D:=D) (F:=F) (Z:=Z)) t := by
  classical
  unfold GateSchedule.state
  rw [density_reindex_encode]
  apply density_ext
  change partialTraceRight (_ * ((coherentInitial (D:=D) (F:=F) (Z:=Z)).reindex
    unpackCoherentEnvironment).matrix * _) = _
  rw [unpack_coherent_unitary,partialTraceRight_local_isometry _
    (1 : CMatrix (Basis F) _) (by simp [IsEncoding])]
  have hm := congrArg Density.matrix (coherentInitial_trace_environment (D:=D) (F:=F) (Z:=Z))
  change (S.cumulative t ⊗ₖ 1) *
    (((coherentInitial (D:=D) (F:=F) (Z:=Z)).reindex unpackCoherentEnvironment).marginalRight).matrix *
      (S.cumulative t ⊗ₖ 1)ᴴ = _
  rw [hm]
  rfl

def conditionedAccess (S : GateSchedule physicalOrder) (clock : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (formation : F → Bool) :=
  ((S.state (quantumScheduleInitial (D:=D) (Z:=Z) formation) clock.val).reindex
    (referenceAccessChart (accessSet (order:=physicalOrder) clock J))).marginalRight

theorem access_formation_average (S : GateSchedule physicalOrder) (clock : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (referenceAccess (jointAt S clock J)).matrix =
      (Fintype.card (F → Bool) : ℂ)⁻¹ • ∑ f,(conditionedAccess S clock J f).matrix := by
  rw [jointAt,coherent_trace_referenceAccess,state_trace_formation]
  have hs : (S.state (coherentAveragedInitial (D:=D) (F:=F) (Z:=Z)) clock.val).matrix =
      (Fintype.card (F → Bool) : ℂ)⁻¹ •
        ∑ f,(S.state (quantumScheduleInitial (D:=D) (Z:=Z) f) clock.val).matrix := by
    change (S.cumulative clock.val ⊗ₖ 1) * (coherentAveragedInitial (D:=D) (F:=F) (Z:=Z)).matrix *
      (S.cumulative clock.val ⊗ₖ 1)ᴴ = _
    rw [coherentAveragedInitial_matrix,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
    rfl
  ext a b
  simp only [Density.marginalRight,Density.reindex,partialTraceRight,Matrix.submatrix_apply,
    hs,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,Finset.mul_sum]
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [conditionedAccess,Density.marginalRight,Density.reindex,partialTraceRight,
    Matrix.submatrix_apply,Finset.mul_sum]

end SixBirdsBH.Research.WeakNoisyOriginal
