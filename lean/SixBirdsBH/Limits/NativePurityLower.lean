import SixBirdsBH.Limits.UniformPurity.Original
import SixBirdsBH.Recovery.Restriction

/-!
Source candidate only; no compiler receipt is asserted.

Pointwise lower purity for arbitrary physical unitaries and actual conditioned
original inputs. The inaccessible reference remains in the complementary
purification. No rank bound, lower purity estimate, Clifford restriction,
or source-moment bound is supplied as a field.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Limits.NativePurityLower

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction

section PureComplement

variable {A B I E : Type*}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

/-- A genuine pure bipartition has the purity of its actual complementary
marginal, whose finite dimension earns the lower bound. -/
theorem pure_marginal_purity_lower (ρ : Density (A × B)) (hρ : HasPureKet ρ) :
    1 / (Fintype.card B : ℝ) ≤ purity ρ.marginalRight := by
  rw [UniformPurity.hasPureKet_marginal_purity ρ hρ]
  simpa only [one_div] using
    inv_card_le_purity (ρ.reindex (Equiv.prodComm A B)).marginalRight

/-- Keep the actual reference in the complement of the physical cut. -/
def purificationCut (cut : I ≃ A × B) : (I × E) ≃ A × (B × E) :=
  (Equiv.prodCongr cut (Equiv.refl E)).trans (Equiv.prodAssoc A B E)

/-- Exact tracing order: discarding hole and reference together gives the
same radiation state as first discarding reference from the full state. -/
theorem purificationCut_marginal (cut : I ≃ A × B) (ρ : Density (I × E)) :
    (ρ.reindex (purificationCut (E := E) cut)).marginalRight =
      (ρ.marginalRight.reindex cut).marginalRight := by
  rw [purificationCut, ← density_reindex_trans, ← density_marginal_assoc,
    density_marginal_reindex_prod]

/-- Pointwise complementary-purification bound. It includes all degenerate
wire cuts: the retained and complementary basis types may be singletons. -/
theorem pure_physical_cut_lower (cut : I ≃ A × B) (ρ : Density (I × E))
    (hρ : HasPureKet ρ) :
    1 / ((Fintype.card B : ℝ) * (Fintype.card E : ℝ)) ≤
      purity (ρ.marginalRight.reindex cut).marginalRight := by
  have hp := hρ.reindex (purificationCut (E := E) cut)
  have h := pure_marginal_purity_lower
    (ρ.reindex (purificationCut (E := E) cut)) hp
  rw [purificationCut_marginal] at h
  simpa only [Fintype.card_prod, Nat.cast_mul] using h

/-- Apply an arbitrary physical square isometry, leaving the entire actual
reference untouched. There is no native/Clifford restriction in this law. -/
def physicalEvolution (ρ : Density (I × E)) (U : CMatrix I I) (hU : IsEncoding U) :
    Density (I × E) :=
  ρ.encode (U ⊗ₖ (1 : CMatrix E E))
    (local_product_isometry U 1 hU (by simp [IsEncoding]))

theorem physicalEvolution_pure (ρ : Density (I × E)) (hρ : HasPureKet ρ)
    (U : CMatrix I I) (hU : IsEncoding U) : HasPureKet (physicalEvolution ρ U hU) :=
  hρ.encode _ _

/-- Exact physical marginal return from the evolved full purification. -/
theorem physicalEvolution_marginal (ρ : Density (I × E))
    (U : CMatrix I I) (hU : IsEncoding U) :
    (physicalEvolution ρ U hU).marginalRight = ρ.marginalRight.encode U hU := by
  apply density_ext
  change partialTraceRight ((U ⊗ₖ (1 : CMatrix E E)) * ρ.matrix *
    (U ⊗ₖ (1 : CMatrix E E))ᴴ) = U * partialTraceRight ρ.matrix * Uᴴ
  exact partialTraceRight_local_isometry U (1 : CMatrix E E)
    (by simp [IsEncoding]) ρ.matrix

/-- The original physical radiation purity is at least 1/(hole*reference)
for EVERY physical unitary, before taking any source expectation. -/
theorem physical_unitary_purity_lower (cut : I ≃ A × B) (ρ : Density (I × E))
    (hρ : HasPureKet ρ) (U : CMatrix I I) (hU : IsEncoding U) :
    1 / ((Fintype.card B : ℝ) * (Fintype.card E : ℝ)) ≤
      purity ((ρ.marginalRight.encode U hU).reindex cut).marginalRight := by
  have h := pure_physical_cut_lower cut (physicalEvolution ρ U hU)
    (physicalEvolution_pure ρ hρ U hU)
  rw [physicalEvolution_marginal] at h
  exact h

theorem physical_unitary_excess_nonneg (cut : I ≃ A × B) (ρ : Density (I × E))
    (hρ : HasPureKet ρ) (U : CMatrix I I) (hU : IsEncoding U) :
    0 ≤ purity ((ρ.marginalRight.encode U hU).reindex cut).marginalRight -
      1 / ((Fintype.card B : ℝ) * (Fintype.card E : ℝ)) :=
  sub_nonneg.mpr (physical_unitary_purity_lower cut ρ hρ U hU)

end PureComplement

section ConditionedOriginal

variable {D F Z R H : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]

/-- Actual conditioned classical input: its empty reference has dimension 1.
The source constructor proves purity; none is an endpoint premise. -/
theorem classical_conditioned_purity_lower
    (cut : ClassicalWires D F Z ≃ R ⊕ H) (d : D → Bool) (f : F → Bool)
    (U : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z)))
    (hU : IsEncoding U) :
    1 / (Fintype.card (Basis H) : ℝ) ≤
      purity ((((classicalScheduleInitial (Z := Z) d f).marginalRight.encode U hU).reindex
        (cutBasisEquiv cut)).marginalRight) := by
  have h := physical_unitary_purity_lower (cutBasisEquiv cut)
    (classicalScheduleInitial (Z := Z) d f) (classicalScheduleInitial_pure d f) U hU
  simpa only [Basis, Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one,
    mul_one] using h

/-- Actual conditioned quantum input: the diary reference has dimension
r=card(Basis D)=2^m. It remains inaccessible and is included in the complement. -/
theorem quantum_conditioned_purity_lower
    (cut : ClassicalWires D F Z ≃ R ⊕ H) (f : F → Bool)
    (U : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z)))
    (hU : IsEncoding U) :
    1 / ((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis D) : ℝ)) ≤
      purity ((((quantumScheduleInitial (D := D) (Z := Z) f).marginalRight.encode U hU).reindex
        (cutBasisEquiv cut)).marginalRight) :=
  physical_unitary_purity_lower (cutBasisEquiv cut)
    (quantumScheduleInitial (D := D) (Z := Z) f) (quantumScheduleInitial_pure f) U hU

/-- Actual pointwise nonnegative classical excess, available to finite Markov
without a purity/rank/positivity field. -/
theorem classical_conditioned_excess_nonneg
    (cut : ClassicalWires D F Z ≃ R ⊕ H) (d : D → Bool) (f : F → Bool)
    (U : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z)))
    (hU : IsEncoding U) :
    0 ≤ purity ((((classicalScheduleInitial (Z := Z) d f).marginalRight.encode U hU).reindex
        (cutBasisEquiv cut)).marginalRight) - 1 / (Fintype.card (Basis H) : ℝ) :=
  sub_nonneg.mpr (classical_conditioned_purity_lower cut d f U hU)

/-- Actual pointwise nonnegative quantum excess, conditioned on the pure
formation member and retaining the original diary reference. -/
theorem quantum_conditioned_excess_nonneg
    (cut : ClassicalWires D F Z ≃ R ⊕ H) (f : F → Bool)
    (U : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z)))
    (hU : IsEncoding U) :
    0 ≤ purity ((((quantumScheduleInitial (D := D) (Z := Z) f).marginalRight.encode U hU).reindex
        (cutBasisEquiv cut)).marginalRight) -
      1 / ((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis D) : ℝ)) :=
  sub_nonneg.mpr (quantum_conditioned_purity_lower cut f U hU)

end ConditionedOriginal

#print axioms pure_marginal_purity_lower
#print axioms purificationCut_marginal
#print axioms pure_physical_cut_lower
#print axioms physicalEvolution_pure
#print axioms physicalEvolution_marginal
#print axioms physical_unitary_purity_lower
#print axioms physical_unitary_excess_nonneg
#print axioms classical_conditioned_purity_lower
#print axioms quantum_conditioned_purity_lower
#print axioms classical_conditioned_excess_nonneg
#print axioms quantum_conditioned_excess_nonneg

end SixBirdsBH.Limits.NativePurityLower
