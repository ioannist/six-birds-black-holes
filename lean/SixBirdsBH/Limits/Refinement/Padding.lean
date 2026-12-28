import SixBirdsBH.Evaporation.WordPreparation
import SixBirdsBH.Evaporation.ScheduleTerminal
import SixBirdsBH.Evaporation.ScheduleCompiler

/-! An actual alternative finite refinement: map the SAME chronological
Clifford word into the old summand and append fresh-zero spectator wires.
Arbitrary correlations with an untouched external R (in particular Ref/E_F)
are retained. The old readout is obtained by tracing only the new spectators.
This does NOT assert equality with the original larger random/uniform ensemble,
nor construct a larger LegalSchedule or identify a continuum/asymptotic target. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Limits.Refinement.Padding
open SixBirdsQGGR SixBirdsBH.Evaporation

variable {W V R : Type*} [Fintype W] [DecidableEq W]
  [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]

/-- The actual typed old gates never act on a spectator. -/
def padWord (w : List (CliffordGate W)) : List (CliffordGate (W ⊕ V)) :=
  w.map (CliffordGate.map (Function.Embedding.inl : W ↪ W ⊕ V))

/-- Reassociate old physical/external ports and new spectator ports only. -/
def splitPadding : (Basis (W ⊕ V) × R) ≃ ((Basis W × R) × Basis V) where
  toFun x := ((fun w => x.1 (.inl w), x.2), fun v => x.1 (.inr v))
  invFun x := (Sum.elim x.1.1 x.2, x.1.2)
  left_inv x := by
    apply Prod.ext
    · funext w
      cases w <;> rfl
    · rfl
  right_inv x := rfl

/-- Append an actual pure zero density; do not assume the resulting state. -/
def padSource (rho : Density (Basis W × R)) : Density (Basis (W ⊕ V) × R) :=
  (rho.tensor (basisState (zeroWord V))).reindex splitPadding.symm

/-- The actual chronological physical operator, with external R untouched. -/
def evolve (w : List (CliffordGate W)) (rho : Density (Basis W × R)) :
    Density (Basis W × R) :=
  rho.encode (cliffordCircuitMatrix w ⊗ₖ (1 : CMatrix R R))
    (local_product_isometry _ _ (cliffordCircuit_isClifford w).1 (by simp [IsEncoding]))

/-- Physical return map: discard exactly the newly appended spectator wires. -/
def project (rho : Density (Basis (W ⊕ V) × R)) : Density (Basis W × R) :=
  (rho.reindex splitPadding).marginalRight

/-- Full operator identity, not merely equality on the prepared source. -/
theorem padWord_matrix (w : List (CliffordGate W)) :
    cliffordCircuitMatrix (padWord (V:=V) w) =
      tensorOnSum (cliffordCircuitMatrix w) (1 : CMatrix (Basis V) _) :=
  cliffordWord_map_inl w

/-- Every prefix is the SAME chronological gate prefix in the larger carrier. -/
theorem padWord_take (w : List (CliffordGate W)) (t : ℕ) :
    padWord (V:=V) (w.take t) = (padWord (V:=V) w).take t := by
  simp [padWord, List.map_take]

/-- A concrete zero-word preparation survives this actual embedding. -/
theorem zero_preparation_return (w : List (CliffordGate W)) :
    circuitZeroDensity (padWord (V:=V) w) =
      wireTensor (circuitZeroDensity w) (basisState (zeroWord V)) := by
  have hz : circuitZeroDensity ([] : List (CliffordGate V)) =
      basisState (zeroWord V) := by
    unfold circuitZeroDensity
    exact density_encode_identity _ _
  simpa only [List.map_nil, List.append_nil, hz, padWord] using
    circuitZeroDensity_tensor w ([] : List (CliffordGate V))

/-- Full initial-source equality, including external offdiagonal entries. -/
theorem source_tensor_return (rho : Density (Basis W × R)) :
    (padSource (V:=V) rho).reindex splitPadding =
      rho.tensor (basisState (zeroWord V)) := by
  exact density_reindex_symm _ splitPadding.symm

private theorem operator_chart (w : List (CliffordGate W)) :
    relocate (splitPadding (W:=W) (V:=V) (R:=R))
        (cliffordCircuitMatrix (padWord (V:=V) w) ⊗ₖ (1 : CMatrix R R)) =
      (cliffordCircuitMatrix w ⊗ₖ (1 : CMatrix R R)) ⊗ₖ
        (1 : CMatrix (Basis V) (Basis V)) := by
  rw [padWord_matrix]
  ext ⟨⟨a,r⟩,v⟩ ⟨⟨b,s⟩,u⟩
  change tensorOnSum (cliffordCircuitMatrix w) (1 : CMatrix (Basis V) _)
      (Sum.elim a v) (Sum.elim b u) * (1 : CMatrix R R) r s =
    (cliffordCircuitMatrix w a b * (1 : CMatrix R R) r s) *
      (1 : CMatrix (Basis V) _) v u
  change (cliffordCircuitMatrix w a b * (1 : CMatrix (Basis V) _) v u) *
      (1 : CMatrix R R) r s =
    (cliffordCircuitMatrix w a b * (1 : CMatrix R R) r s) *
      (1 : CMatrix (Basis V) _) v u
  ring

/-- Full padded physical evolution equals old evolution tensor fresh zero.
No product assumption is made between original physical W and external R. -/
theorem evolution_tensor_return (w : List (CliffordGate W))
    (rho : Density (Basis W × R)) :
    (evolve (padWord (V:=V) w) (padSource (V:=V) rho)).reindex splitPadding =
      (evolve w rho).tensor (basisState (zeroWord V)) := by
  apply density_ext
  change relocate splitPadding
      ((cliffordCircuitMatrix (padWord (V:=V) w) ⊗ₖ (1 : CMatrix R R)) *
        (padSource (V:=V) rho).matrix *
        (cliffordCircuitMatrix (padWord (V:=V) w) ⊗ₖ (1 : CMatrix R R))ᴴ) =
    ((cliffordCircuitMatrix w ⊗ₖ (1 : CMatrix R R)) * rho.matrix *
        (cliffordCircuitMatrix w ⊗ₖ (1 : CMatrix R R))ᴴ) ⊗ₖ
      (basisState (zeroWord V)).matrix
  simp only [relocate_mul, relocate_adjoint, operator_chart]
  have hs : relocate splitPadding (padSource (V:=V) rho).matrix =
      rho.matrix ⊗ₖ (basisState (zeroWord V)).matrix :=
    congrArg Density.matrix (source_tensor_return (V:=V) rho)
  rw [hs, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Exact original full-source return, retaining R and tracing only V. -/
theorem projected_evolution_return (w : List (CliffordGate W))
    (rho : Density (Basis W × R)) :
    project (evolve (padWord (V:=V) w) (padSource (V:=V) rho)) = evolve w rho := by
  unfold project
  rw [evolution_tensor_return, density_tensor_marginal]

/-- Actual primitive gate-count prefixes; t beyond the word is also included. -/
theorem prefix_return (w : List (CliffordGate W))
    (rho : Density (Basis W × R)) (t : ℕ) :
    project (evolve ((padWord (V:=V) w).take t) (padSource (V:=V) rho)) =
      evolve (w.take t) rho := by
  rw [← padWord_take]
  exact projected_evolution_return _ _

/-- Any old cut/access chart can be read AFTER the proved physical projection. -/
theorem access_return {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (cut : (Basis W × R) ≃ (A × B))
    (w : List (CliffordGate W)) (rho : Density (Basis W × R)) :
    ((project (evolve (padWord (V:=V) w) (padSource (V:=V) rho))).reindex cut).marginalRight =
      ((evolve w rho).reindex cut).marginalRight := by
  rw [projected_evolution_return]

/-- Spectators remain physically pure zero, a discriminating altered-law port. -/
theorem spectator_return (w : List (CliffordGate W))
    (rho : Density (Basis W × R)) :
    (((evolve (padWord (V:=V) w) (padSource (V:=V) rho)).reindex splitPadding).reindex
      (Equiv.prodComm _ _)).marginalRight = basisState (zeroWord V) := by
  rw [evolution_tensor_return]
  apply density_ext
  ext v u
  change (∑ a, (evolve w rho).matrix a a * (basisState (zeroWord V)).matrix v u) =
    (basisState (zeroWord V)).matrix v u
  rw [← Finset.sum_mul]
  change Matrix.trace (evolve w rho).matrix * (basisState (zeroWord V)).matrix v u =
    (basisState (zeroWord V)).matrix v u
  rw [(evolve w rho).trace_one, one_mul]

/-- The padding image excludes a legal gate on a new wire. Hence even the
word carriers are not silently identified with the full larger ensemble. -/
theorem spectator_gate_excluded (w : List (CliffordGate W)) (q : V) :
    CliffordGate.single .h (Sum.inr q) ∉ padWord (V:=V) w := by
  intro h
  obtain ⟨g,_,hg⟩ := List.mem_map.mp h
  cases g <;> simp [CliffordGate.map] at hg

section Schedule
variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ} {order : W ≃ Fin n}

/-- Actual evaporation time: the padded word is the SAME compiled old prefix. -/
theorem schedule_state_return (S : LegalSchedule order)
    (rho : Density (Basis W × Basis E)) (t : ℕ) :
    project (evolve (padWord (V:=V) (S.compiled t)) (padSource (V:=V) rho)) =
      S.state rho t := by
  rw [projected_evolution_return]
  apply density_ext
  change (cliffordCircuitMatrix (S.compiled t) ⊗ₖ (1 : CMatrix (Basis E) _)) *
      rho.matrix * (cliffordCircuitMatrix (S.compiled t) ⊗ₖ (1 : CMatrix (Basis E) _))ᴴ =
    (S.cumulative t ⊗ₖ (1 : CMatrix (Basis E) _)) * rho.matrix *
      (S.cumulative t ⊗ₖ (1 : CMatrix (Basis E) _))ᴴ
  rw [S.compiled_matrix]

/-- The old physical evaporation cut and all inaccessible references survive. -/
theorem schedule_access_return (S : LegalSchedule order)
    (rho : Density (Basis W × Basis E)) (t : ℕ) :
    ((project (evolve (padWord (V:=V) (S.compiled t)) (padSource (V:=V) rho))).reindex
      (LegalSchedule.chart order t)).marginalRight = (S.atCut rho t).marginalRight := by
  rw [schedule_state_return]
  rfl

/-- Exact entropy on the ORIGINAL radiation port, with its terminal clock rule. -/
theorem schedule_entropy_return (S : LegalSchedule order)
    (rho : Density (Basis W × Basis E)) (t : ℕ) :
    renyiTwoBits (((project (evolve (padWord (V:=V) (S.compiled (min t n)))
      (padSource (V:=V) rho))).reindex (LegalSchedule.chart order (min t n))).marginalRight) =
      S.entropy rho t := by
  rw [schedule_access_return]
  rfl

end Schedule
end SixBirdsBH.Limits.Refinement.Padding
