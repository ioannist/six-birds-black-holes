import SixBirdsBH.Evaporation.ScheduleCuts

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E]

/-- Step t contains gates only on the still-active physical wires. Previously
emitted radiation and inaccessible environment wires are absent from its type. -/
structure LegalSchedule (order : P ≃ Fin n) where
  word : (t : Fin n) → List (CliffordGate (Hole order t.val))

namespace LegalSchedule
variable {order : P ≃ Fin n}

def stepPhysical (S : LegalSchedule order) (t : Fin n) : CMatrix (Basis P) (Basis P) :=
  relocate (wireBasisEquiv (physicalCut order t.val).symm)
    (tensorOnSum (1 : CMatrix (Basis (Radiation order t.val)) _) (cliffordCircuitMatrix (S.word t)))

theorem stepPhysical_isClifford (S : LegalSchedule order) (t : Fin n) :
    IsWireClifford (S.stepPhysical t) := by
  exact isWireClifford_relabel (physicalCut order t.val).symm _
    (isWireClifford_tensor 1 _ identity_isWireClifford (cliffordCircuit_isClifford _))

theorem stepPhysical_cut (S : LegalSchedule order) (t : Fin n) :
    relocate (cutBasisEquiv (physicalCut order t.val)) (S.stepPhysical t) =
      (1 : CMatrix (Basis (Radiation order t.val)) _) ⊗ₖ cliffordCircuitMatrix (S.word t) := by
  unfold cutBasisEquiv stepPhysical
  rw [← relocate_trans]
  rw [show wireBasisEquiv (physicalCut order t.val).symm =
    (wireBasisEquiv (physicalCut order t.val)).symm from rfl, relocate_inverse]
  exact relocate_inverse _ _

/-- Chronological cumulative physical circuit, frozen once all n wires emit. -/
def cumulative (S : LegalSchedule order) : ℕ → CMatrix (Basis P) (Basis P)
  | 0 => 1
  | t+1 => if h : t < n then S.stepPhysical ⟨t,h⟩ * S.cumulative t else S.cumulative t

theorem cumulative_isClifford (S : LegalSchedule order) (t : ℕ) :
    IsWireClifford (S.cumulative t) := by
  induction t with
  | zero => exact identity_isWireClifford
  | succ t ih =>
    simp only [cumulative]
    split
    · exact isWireClifford_mul _ _ (S.stepPhysical_isClifford _) ih
    · exact ih

theorem cumulative_absorbing (S : LegalSchedule order) (t : ℕ) (ht : n ≤ t) :
    S.cumulative t = S.cumulative n := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => simpa [cumulative,show ¬t<n by omega] using ih

def chart (order : P ≃ Fin n) (t : ℕ) :
    (Basis P × Basis E) ≃
      (Basis (Radiation order t) × (Basis (Hole order t) × Basis E)) :=
  (Equiv.prodCongr (cutBasisEquiv (physicalCut order t)) (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _)

def state (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) (t : ℕ) :
    Density (Basis P × Basis E) :=
  ρ.encode (S.cumulative t ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))
    (local_product_isometry _ 1 (S.cumulative_isClifford t).1 (by simp [IsEncoding]))

def atCut (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) (t : ℕ) :=
  (S.state ρ t).reindex (chart order t)

def entropy (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) (t : ℕ) : ℝ :=
  renyiTwoBits (S.atCut ρ (min t n)).marginalRight

theorem entropy_absorbing (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (t : ℕ) (ht : n ≤ t) : S.entropy ρ t = S.entropy ρ n := by
  exact congrArg (fun j : ℕ => renyiTwoBits (S.atCut ρ j).marginalRight)
    (show min t n = min n n by omega)

theorem state_succ (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (t : ℕ) (ht : t < n) :
    S.state ρ (t+1) = (S.state ρ t).encode
      (S.stepPhysical ⟨t,ht⟩ ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))
      (local_product_isometry _ 1 (S.stepPhysical_isClifford _).1 (by simp [IsEncoding])) := by
  apply density_ext
  simp only [state, cumulative, dif_pos ht, Density.encode]
  rw [show (S.stepPhysical ⟨t,ht⟩ * S.cumulative t) ⊗ₖ (1 : CMatrix (Basis E) (Basis E)) =
    (S.stepPhysical ⟨t,ht⟩ ⊗ₖ 1) * (S.cumulative t ⊗ₖ 1) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem state_hasPureKet (S : LegalSchedule order) {ρ : Density (Basis P × Basis E)}
    (hρ : HasPureKet ρ) (t : ℕ) : HasPureKet (S.state ρ t) := hρ.encode _ _

theorem stepPhysical_chart (S : LegalSchedule order) (t : Fin n) :
    relocate (chart (E:=E) order t.val)
      (S.stepPhysical t ⊗ₖ (1 : CMatrix (Basis E) (Basis E))) =
    (1 : CMatrix (Basis (Radiation order t.val)) _) ⊗ₖ
      (cliffordCircuitMatrix (S.word t) ⊗ₖ (1 : CMatrix (Basis E) (Basis E))) := by
  ext ⟨r,⟨h,e⟩⟩ ⟨s,⟨j,f⟩⟩
  have hc := congrArg (fun M => M (r,h) (s,j)) (S.stepPhysical_cut t)
  change (S.stepPhysical t) ((cutBasisEquiv (physicalCut order t.val)).symm (r,h))
    ((cutBasisEquiv (physicalCut order t.val)).symm (s,j)) *
      (1 : CMatrix (Basis E) (Basis E)) e f = _
  change (S.stepPhysical t) ((cutBasisEquiv (physicalCut order t.val)).symm (r,h))
    ((cutBasisEquiv (physicalCut order t.val)).symm (s,j)) = _ at hc
  rw [hc]
  simp only [Matrix.kronecker_apply, mul_assoc]

theorem state_succ_at_old_cut (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (t : ℕ) (ht : t < n) :
    (S.state ρ (t+1)).reindex (chart order t) =
      interiorEvolution (S.atCut ρ t)
        (cliffordCircuitMatrix (S.word ⟨t,ht⟩) ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))
        (local_product_isometry _ 1 (cliffordCircuit_isClifford _).1 (by simp [IsEncoding])) := by
  rw [S.state_succ ρ t ht, density_reindex_encode]
  apply density_ext
  change _ * (S.atCut ρ t).matrix * _ = _
  rw [S.stepPhysical_chart (E:=E) ⟨t,ht⟩]
  rfl

theorem radiation_preserved_before_emission (S : LegalSchedule order)
    (ρ : Density (Basis P × Basis E)) (t : ℕ) (ht : t < n) :
    ((S.state ρ (t+1)).reindex (chart order t)).marginalRight =
      (S.atCut ρ t).marginalRight := by
  rw [S.state_succ_at_old_cut ρ t ht, interiorEvolution_marginal]

end LegalSchedule
end SixBirdsBH.Evaporation
