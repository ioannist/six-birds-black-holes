import SixBirdsBH.Access.Partner.Source

/-! Actual clock-subtype basis charts. The native Bool register in the readout
adapter is EXACTLY current radiation at cut2, not a larger exterior carrier. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Exploration.PartnerHistory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

def earlyWireEquiv : Radiation nativeOrder 2 ≃ Bool :=
  (radiationFinEquiv nativeOrder 2 (by decide)).trans finTwoEquiv

def holeWireEquiv : Hole nativeOrder 2 ≃ Bool :=
  (holeFinEquiv nativeOrder 2).trans finTwoEquiv

def earlyBasisChart : Basis (Radiation nativeOrder 2) ≃ (Qubit × Qubit) :=
  (wireBasisEquiv earlyWireEquiv).trans twoBasisEquiv

def holeBasisChart : Basis (Hole nativeOrder 2) ≃ (Qubit × Qubit) :=
  ((wireBasisEquiv holeWireEquiv).trans twoBasisEquiv).trans (Equiv.prodComm _ _)

def actualOriginalCutChart : Basis NativeWires ≃ Quad :=
  ((cutBasisEquiv (physicalCut nativeOrder 2)).trans
    (Equiv.prodCongr earlyBasisChart holeBasisChart)).trans (Equiv.prodComm _ _)

theorem actual_cut_basis_chart : actualOriginalCutChart=physicalChart := by
  apply Equiv.ext
  intro b
  rfl

theorem original_actual_cut_density (d : Bool) :
    (((originalFull d 2).marginalRight).reindex actualOriginalCutChart)=preparedPhysical d := by
  rw [actual_cut_basis_chart]
  exact original_physical_return d 2 (by decide)

#print axioms actual_cut_basis_chart
#print axioms original_actual_cut_density
end SixBirdsBH.Exploration.PartnerHistory
