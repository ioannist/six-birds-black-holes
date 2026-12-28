import SixBirdsBH.Recovery.ChannelComposition

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def attachUnit (O : Type*) : O ≃ (O × Unit) where
  toFun o := (o,())
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv p := by cases p.2; rfl

/-- A basis relabeling implemented as a complete physical channel. -/
def reindexFamily (e : I ≃ O) : KrausFamily I O Unit := traceFamily (e.trans (attachUnit O))

theorem reindexFamily_reference {R : Type*} [Fintype R] [DecidableEq R]
    (e : I ≃ O) (ρ : Density (R × I)) :
    ((reindexFamily e).withReference R).apply ρ=ρ.reindex (Equiv.prodCongr (Equiv.refl R) e) := by
  rw [reindexFamily,traceFamily_reference]
  apply density_ext
  ext ⟨r,o⟩ ⟨s,p⟩
  simp [Density.marginalRight,Density.reindex,partialTraceRight,referenceTraceChart,attachUnit]

end SixBirdsBH.Recovery
