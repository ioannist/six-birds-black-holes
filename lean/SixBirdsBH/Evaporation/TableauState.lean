import SixBirdsBH.Evaporation.SignedTableau

noncomputable section
open scoped BigOperators Matrix

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- An ordered product of selected signed rows. No commutativity assertion
about arbitrary Pauli rows is needed for this definition. -/
def selectedRowProduct (rows : W → Pauli W) (v : W → ZMod 2) : List W → Pauli W
  | [] => identityPauli W
  | w::ws => if v w=0 then selectedRowProduct rows v ws
    else (rows w).multiply (selectedRowProduct rows v ws)

theorem selectedRowProduct_matrix (word : List (CliffordGate W))
    (v : W → ZMod 2) (wires : List W) :
    (selectedRowProduct (signedTableau word) v wires).matrix =
      transportedCoefficient word ((wires.map (fun w => v w • Pi.single w 1)).sum) := by
  induction wires with
  | nil => simp [selectedRowProduct,identityPauli_matrix,transportedCoefficient_zero]
  | cons w ws ih =>
    by_cases hv : v w=0
    · simpa [selectedRowProduct,hv] using ih
    · have hv1 : v w=1 := by
        generalize v w = c at *
        fin_cases c <;> simp_all
      simp only [selectedRowProduct,hv1,one_ne_zero,↓reduceIte,Pauli.multiply_matrix,ih,
        List.map_cons,List.sum_cons,one_smul,transportedCoefficient_add]
      rw [show transportedCoefficient word (Pi.single w 1) = (signedTableau word w).matrix
        from signedTableau_recognized word w]

/-- The full signed group represented by the n rows, indexed by binary
coefficients and using the owned finite enumeration of named wires. -/
def tableauElement (word : List (CliffordGate W)) (v : W → ZMod 2) : Pauli W :=
  selectedRowProduct (signedTableau word) v Finset.univ.toList

theorem tableauElement_matrix (word : List (CliffordGate W)) (v : W → ZMod 2) :
    (tableauElement word v).matrix = transportedCoefficient word v := by
  rw [tableauElement,selectedRowProduct_matrix,Finset.sum_map_toList,coefficient_basis_sum]

/-- Full density interpretation of the explicitly updated n-row signed
tableau, not only its binary entropy. No group/state equality is supplied. -/
theorem circuitZeroDensity_tableau_expansion (word : List (CliffordGate W)) :
    (circuitZeroDensity word).matrix = (Fintype.card (Basis W) : ℂ)⁻¹ •
      ∑ v : W → ZMod 2, (tableauElement word v).matrix := by
  rw [circuitZeroDensity_expansion]
  congr 1
  symm
  calc
    _ = ∑ v : W → ZMod 2, (stabilizerFamily word (coefficientEquiv W v)).matrix := by
      apply Finset.sum_congr rfl
      intro v _
      rw [tableauElement_matrix]
      exact stabilizerFamily_conjugation _ _
    _ = _ := (coefficientEquiv W).sum_comp (fun z : W → Bool => (stabilizerFamily word z).matrix)

end SixBirdsBH.Evaporation
