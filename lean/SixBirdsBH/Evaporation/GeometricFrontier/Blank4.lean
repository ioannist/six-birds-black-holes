import SixBirdsBH.Evaporation.GeometricFrontier.Density4
import SixBirdsBH.Recovery.ChannelOperator

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Extract DF and the unchanged E first, retaining both original blanks last. -/
def zeroBlankOutputChart4 : (Basis (Fin 4) × Basis E) ≃ ((PairSpace × Basis E) × PairSpace) where
  toFun p := (((p.1 0,p.1 1),p.2),(p.1 2,p.1 3))
  invFun p := (![p.1.1.1,p.1.1.2,p.2.1,p.2.2],p.1.2)
  left_inv p := by
    apply Prod.ext
    · funext q; fin_cases q <;> rfl
    · rfl
  right_inv _ := rfl

theorem zeroBlank4_environment_operator :
    zeroBlankInclusion4 ⊗ₖ (1 : CMatrix (Basis E) _) =
      (appendBasisFamily (zeroBlankOutputChart4 (E:=E)) (0,0)).op () := by
  ext ⟨p,e⟩ ⟨d,f⟩
  have hc : zeroBlankOutputChart4 (p,e) = ((d,f),(0,0)) ↔
      fourBasisChart p = (d.1,d.2,0,0) ∧ e=f := by
    simp [zeroBlankOutputChart4,fourBasisChart,Prod.mk.injEq,Prod.ext_iff,and_assoc,and_left_comm,and_comm]
  change (if fourBasisChart p = (d.1,d.2,0,0) then (1 : ℂ) else 0) *
    (if e=f then 1 else 0) = if zeroBlankOutputChart4 (p,e) = ((d,f),(0,0)) then 1 else 0
  simp only [hc]
  by_cases hp : fourBasisChart p = (d.1,d.2,0,0) <;> by_cases he : e=f <;> simp [hp,he]

/-- Arbitrary DF/E density with the two original zero blanks, in a proved chart. -/
theorem zeroBlankInput4_tensor (σ : Density (PairSpace × Basis E)) :
    zeroBlankInput4 σ =
      (σ.tensor (basisState (0,0))).reindex (zeroBlankOutputChart4 (E:=E)).symm := by
  apply density_ext
  change (zeroBlankInclusion4 ⊗ₖ (1 : CMatrix (Basis E) _)) * σ.matrix *
    (zeroBlankInclusion4 ⊗ₖ (1 : CMatrix (Basis E) _))ᴴ = _
  rw [zeroBlank4_environment_operator]
  simpa only [krausMap,Fintype.sum_unique,Density.tensor,Density.reindex] using
    appendBasisFamily_map (zeroBlankOutputChart4 (E:=E)) (0,0) σ.matrix

theorem zeroBlankInput4_entry (σ : Density (PairSpace × Basis E))
    (p q : Basis (Fin 4)) (e f : Basis E) :
    (zeroBlankInput4 σ).matrix (p,e) (q,f) =
      σ.matrix ((p 0,p 1),e) ((q 0,q 1),f) *
        (basisState (0,0) : Density PairSpace).matrix (p 2,p 3) (q 2,q 3) := by
  rw [zeroBlankInput4_tensor]
  rfl

#print axioms zeroBlank4_environment_operator
#print axioms zeroBlankInput4_tensor
#print axioms zeroBlankInput4_entry
end SixBirdsBH.Evaporation.GeometricFrontier
