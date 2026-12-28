import SixBirdsBH.Evaporation.PartialTraceBounds
import SixBirdsBH.Evaporation.CatalogPreparation

noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

/-- Move an emitted register Q from the complement B×Q into radiation A.
This is an actual bijection of all basis coordinates. -/
def emissionRegroup (A B Q : Type*) : (A × (B × Q)) ≃ ((A × Q) × B) where
  toFun p := ((p.1,p.2.2),p.2.1)
  invFun p := (p.1.1,(p.2,p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable {A B Q : Type*} [Fintype A] [Fintype B] [Fintype Q]
  [DecidableEq A] [DecidableEq B] [DecidableEq Q]

omit [DecidableEq A] [DecidableEq B] [DecidableEq Q] in
theorem emission_radiation_marginal (ρ : Density (A × (B × Q))) :
    (ρ.reindex (emissionRegroup A B Q)).marginalRight.marginalRight = ρ.marginalRight := by
  apply density_ext
  ext a a'
  simp only [Density.marginalRight, Density.reindex, partialTraceRight,
    Matrix.submatrix_apply, emissionRegroup, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq A] [DecidableEq B] [DecidableEq Q] in
theorem emission_complement_marginal (ρ : Density (A × (B × Q))) :
    (ρ.reindex (Equiv.prodComm A (B × Q))).marginalRight.marginalRight =
      ((ρ.reindex (emissionRegroup A B Q)).reindex
        (Equiv.prodComm (A × Q) B)).marginalRight := by
  apply density_ext
  ext b b'
  simp only [Density.marginalRight, Density.reindex, partialTraceRight,
    Matrix.submatrix_apply, emissionRegroup, Equiv.coe_fn_symm_mk,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The actual pure-state one-register entropy step. This includes arbitrary
entanglement with B, which can contain all inaccessible reference registers.
Purity of the full state is expressed as its ket factorization. -/
theorem pure_emission_renyiTwoBits_step (ρ : Density (A × (B × Q)))
    (Z : CMatrix A (B × Q)) (hpure : ρ.matrix = IsometricCut.pureMatrix Z)
    (hd : 0 < Fintype.card Q) :
    renyiTwoBits ρ.marginalRight - Real.log (Fintype.card Q) / Real.log 2 ≤
        renyiTwoBits (ρ.reindex (emissionRegroup A B Q)).marginalRight ∧
      renyiTwoBits (ρ.reindex (emissionRegroup A B Q)).marginalRight ≤
        renyiTwoBits ρ.marginalRight + Real.log (Fintype.card Q) / Real.log 2 := by
  have hafter : (ρ.reindex (emissionRegroup A B Q)).matrix =
      IsometricCut.pureMatrix (fun aq b => Z aq.1 (b,aq.2)) := by
    change ρ.matrix.submatrix _ _ = _
    rw [hpure]
    rfl
  constructor
  · rw [pure_marginal_renyiTwoBits ρ Z hpure,
      pure_marginal_renyiTwoBits (ρ.reindex (emissionRegroup A B Q)) _ hafter]
    have h := partialTrace_renyiTwoBits_ge
      (ρ.reindex (Equiv.prodComm A (B × Q))).marginalRight hd
    rw [emission_complement_marginal] at h
    exact h
  · have h := partialTrace_renyiTwoBits_ge
      (ρ.reindex (emissionRegroup A B Q)).marginalRight hd
    rw [emission_radiation_marginal] at h
    linarith

theorem pure_one_qubit_emission_step (ρ : Density (A × (B × Qubit)))
    (Z : CMatrix A (B × Qubit)) (hpure : ρ.matrix = IsometricCut.pureMatrix Z) :
    renyiTwoBits ρ.marginalRight - 1 ≤
        renyiTwoBits (ρ.reindex (emissionRegroup A B Qubit)).marginalRight ∧
      renyiTwoBits (ρ.reindex (emissionRegroup A B Qubit)).marginalRight ≤
        renyiTwoBits ρ.marginalRight + 1 := by
  have h := pure_emission_renyiTwoBits_step ρ Z hpure (by simp [Qubit])
  simpa only [Qubit, Fintype.card_fin, Nat.cast_ofNat,
    div_self (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))] using h

end SixBirdsBH.Evaporation
