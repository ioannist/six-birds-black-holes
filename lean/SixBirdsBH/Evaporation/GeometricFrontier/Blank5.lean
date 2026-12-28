import SixBirdsBH.Evaporation.GeometricFrontier.Density5
import SixBirdsBH.Recovery.ChannelOperator

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {E : Type*} [Fintype E] [DecidableEq E]
abbrev ThreeBlanks := Qubit × Qubit × Qubit

/-- All three reserved original blanks remain in the source chart. -/
def zeroBlankOutputChart5 : (Basis (Fin 5) × Basis E) ≃ ((PairSpace × Basis E) × ThreeBlanks) where
  toFun p := (((p.1 0,p.1 1),p.2),(p.1 2,p.1 3,p.1 4))
  invFun p := (![p.1.1.1,p.1.1.2,p.2.1,p.2.2.1,p.2.2.2],p.1.2)
  left_inv p := by
    apply Prod.ext
    · funext q; fin_cases q <;> rfl
    · rfl
  right_inv _ := rfl

theorem zeroBlankInclusion5_entry (p : Basis (Fin 5)) (d : PairSpace) :
    zeroBlankInclusion5 p d = if fiveBasisChart p=((d.1,d.2,0,0),0) then 1 else 0 := by
  change (if p 4=0 then (if (p 0,p 1,p 2,p 3)=(d.1,d.2,0,0) then (1 : ℂ) else 0) else 0) = _
  by_cases hz : p 4=0 <;> by_cases hl : (p 0,p 1,p 2,p 3)=(d.1,d.2,0,0) <;>
    simp [fiveBasisChart,Prod.mk.injEq,hz,hl]

theorem zeroBlank5_environment_operator :
    zeroBlankInclusion5 ⊗ₖ (1 : CMatrix (Basis E) (Basis E)) =
      (appendBasisFamily (zeroBlankOutputChart5 (E:=E)) (0,0,0)).op () := by
  ext ⟨p,e⟩ ⟨d,f⟩
  have hc : zeroBlankOutputChart5 (p,e) = ((d,f),(0,0,0)) ↔
      fiveBasisChart p=((d.1,d.2,0,0),0) ∧ e=f := by
    simp [zeroBlankOutputChart5,fiveBasisChart,Prod.mk.injEq,Prod.ext_iff,and_assoc,and_left_comm,and_comm]
  change zeroBlankInclusion5 p d * (if e=f then (1 : ℂ) else 0) =
    if zeroBlankOutputChart5 (p,e) = ((d,f),(0,0,0)) then 1 else 0
  rw [zeroBlankInclusion5_entry]
  simp only [hc]
  by_cases hp : fiveBasisChart p=((d.1,d.2,0,0),0) <;> by_cases he : e=f <;> simp [hp,he]

theorem zeroBlankInput5_tensor (σ : Density (PairSpace × Basis E)) :
    zeroBlankInput5 σ =
      (σ.tensor (basisState (0,0,0))).reindex (zeroBlankOutputChart5 (E:=E)).symm := by
  apply density_ext
  change (zeroBlankInclusion5 ⊗ₖ (1 : CMatrix (Basis E) (Basis E))) * σ.matrix *
    (zeroBlankInclusion5 ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))ᴴ = _
  rw [zeroBlank5_environment_operator]
  simpa only [krausMap,Fintype.sum_unique,Density.tensor,Density.reindex] using
    appendBasisFamily_map (zeroBlankOutputChart5 (E:=E)) (0,0,0) σ.matrix

theorem zeroBlankInput5_entry (σ : Density (PairSpace × Basis E))
    (p q : Basis (Fin 5)) (e f : Basis E) :
    (zeroBlankInput5 σ).matrix (p,e) (q,f) =
      σ.matrix ((p 0,p 1),e) ((q 0,q 1),f) *
        (basisState (0,0,0) : Density ThreeBlanks).matrix (p 2,p 3,p 4) (q 2,q 3,q 4) := by
  rw [zeroBlankInput5_tensor]
  rfl

#print axioms zeroBlankInclusion5_entry
#print axioms zeroBlank5_environment_operator
#print axioms zeroBlankInput5_tensor
#print axioms zeroBlankInput5_entry
end SixBirdsBH.Evaporation.GeometricFrontier
