import SixBirdsBH.Evaporation.ScheduleCompiler

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E]

theorem product_schedule_cut (order : P ≃ Fin n) (t : ℕ) :
    (sumBasisEquiv P E).symm.trans (cutBasisEquiv (scheduleCut order t)) =
      (LegalSchedule.chart (E:=E) order t).trans
        (Equiv.prodCongr (Equiv.refl _) (sumBasisEquiv (Hole order t) E).symm) := by
  apply Equiv.ext
  intro p
  apply Prod.ext
  · rfl
  · funext w
    cases w <;> rfl

namespace LegalSchedule
variable {order : P ≃ Fin n}

def extendedWord (S : LegalSchedule order) (E : Type*) (t : ℕ) : List (CliffordGate (P ⊕ E)) :=
  (S.compiled t).map (CliffordGate.map Function.Embedding.inl)

theorem extendedWord_matrix (S : LegalSchedule order) (t : ℕ) :
    cliffordCircuitMatrix (S.extendedWord E t) =
      tensorOnSum (S.cumulative t) (1 : CMatrix (Basis E) _) := by
  rw [extendedWord,cliffordWord_map_inl,S.compiled_matrix]

/-- The flat full-wire circuit returns the complete density of the legal
block schedule, through a proved coordinate map retaining every environment. -/
theorem evolved_wire_eq (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) (t : ℕ) :
    evolvedAtCut (scheduleCut order t) (S.extendedWord E t)
      (ρ.reindex (sumBasisEquiv P E).symm) =
    (S.atCut ρ t).reindex
      (Equiv.prodCongr (Equiv.refl _) (sumBasisEquiv (Hole order t) E).symm) := by
  have he : (ρ.reindex (sumBasisEquiv P E).symm).encode
      (cliffordCircuitMatrix (S.extendedWord E t))
      (cliffordCircuit_isClifford _).1 =
      (S.state ρ t).reindex (sumBasisEquiv P E).symm := by
    unfold state
    rw [density_reindex_encode]
    apply density_ext
    change cliffordCircuitMatrix (S.extendedWord E t) *
      (ρ.reindex (sumBasisEquiv P E).symm).matrix *
      (cliffordCircuitMatrix (S.extendedWord E t))ᴴ = _
    rw [S.extendedWord_matrix]
    rfl
  unfold evolvedAtCut
  rw [he,density_reindex_trans,product_schedule_cut,← density_reindex_trans]
  rfl

theorem evolved_wire_entropy (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) (t : ℕ) :
    renyiTwoBits (evolvedAtCut (scheduleCut order t) (S.extendedWord E t)
      (ρ.reindex (sumBasisEquiv P E).symm)).marginalRight =
      renyiTwoBits (S.atCut ρ t).marginalRight := by
  rw [S.evolved_wire_eq,density_marginal_reindex_prod]
  rfl

theorem entropy_of_wire_preparation (S : LegalSchedule order)
    (ρ σ : Density (Basis P × Basis E)) (p : Pauli (P ⊕ E))
    (h : (ρ.reindex (sumBasisEquiv P E).symm).encode p.matrix p.isometry =
      σ.reindex (sumBasisEquiv P E).symm) (t : ℕ) : S.entropy σ t = S.entropy ρ t := by
  unfold entropy
  rw [← S.evolved_wire_entropy σ,← h,evolvedAtCut_frame_entropy,S.evolved_wire_entropy]

theorem state_tensor (S : LegalSchedule order) (ρ : Density (Basis P))
    (σ : Density (Basis E)) (t : ℕ) :
    S.state (ρ.tensor σ) t =
      (ρ.encode (S.cumulative t) (S.cumulative_isClifford t).1).tensor σ := by
  apply density_ext
  change (S.cumulative t ⊗ₖ (1 : CMatrix (Basis E) _)) * (ρ.matrix ⊗ₖ σ.matrix) *
    (S.cumulative t ⊗ₖ (1 : CMatrix (Basis E) _))ᴴ = _
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
  rfl

theorem product_radiation_marginal (S : LegalSchedule order) (ρ : Density (Basis P))
    (σ : Density (Basis E)) (t : ℕ) :
    (S.atCut (ρ.tensor σ) t).marginalRight =
    ((ρ.encode (S.cumulative t) (S.cumulative_isClifford t).1).reindex
      (cutBasisEquiv (physicalCut order t))).marginalRight := by
  unfold atCut
  rw [S.state_tensor]
  apply density_ext
  ext r s
  let τ := ρ.encode (S.cumulative t) (S.cumulative_isClifford t).1
  change (∑ he : Basis (Hole order t) × Basis E,
    τ.matrix ((cutBasisEquiv (physicalCut order t)).symm (r,he.1))
      ((cutBasisEquiv (physicalCut order t)).symm (s,he.1)) * σ.matrix he.2 he.2) = _
  have ht : (∑ e,σ.matrix e e)=1 := σ.trace_one
  simp only [Fintype.sum_prod_type,← Finset.mul_sum,ht,mul_one]
  rfl

end LegalSchedule
end SixBirdsBH.Evaporation
