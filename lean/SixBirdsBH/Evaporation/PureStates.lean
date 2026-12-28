import SixBirdsBH.Evaporation.ConditionedStates
import SixBirdsBH.Evaporation.PureEvolution

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

def HasPureKet {I : Type*} [Fintype I] (ρ : Density I) : Prop :=
  ∃ v : I → ℂ, ρ.matrix = Matrix.vecMulVec v (star v)

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem basisState_hasPureKet (b : I) : HasPureKet (basisState b) := ⟨_,rfl⟩

theorem HasPureKet.reindex {ρ : Density I} (h : HasPureKet ρ) (e : I ≃ J) :
    HasPureKet (ρ.reindex e) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v ∘ e.symm, ?_⟩
  change ρ.matrix.submatrix e.symm e.symm = _
  rw [hv]
  rfl

theorem HasPureKet.tensor {ρ : Density I} {σ : Density J}
    (hρ : HasPureKet ρ) (hσ : HasPureKet σ) : HasPureKet (ρ.tensor σ) := by
  obtain ⟨v,hv⟩ := hρ
  obtain ⟨w,hw⟩ := hσ
  refine ⟨fun p => v p.1 * w p.2, ?_⟩
  change (ρ.matrix ⊗ₖ σ.matrix) = _
  rw [hv,hw]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul]
  ring

theorem HasPureKet.encode {ρ : Density I} (h : HasPureKet ρ)
    (U : CMatrix I I) (hU : IsEncoding U) : HasPureKet (ρ.encode U hU) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨U *ᵥ v, ?_⟩
  change U*ρ.matrix*Uᴴ = _
  rw [hv, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem HasPureKet.idempotent {ρ : Density I} (h : HasPureKet ρ) : ρ.matrix*ρ.matrix=ρ.matrix := by
  obtain ⟨v,hv⟩ := h
  have hn : star v ⬝ᵥ v = 1 := by
    rw [dotProduct_comm, ← Matrix.trace_vecMulVec, ← hv, ρ.trace_one]
  rw [hv, Matrix.vecMulVec_mul_vecMulVec, hn, one_smul]

theorem HasPureKet.entropy_zero {ρ : Density I} (h : HasPureKet ρ) : renyiTwoBits ρ = 0 := by
  rw [renyiTwoBits_eq_purity, h.idempotent, ρ.trace_one]
  simp

theorem HasPureKet.marginal_entropy {ρ : Density (I × J)} (h : HasPureKet ρ) :
    renyiTwoBits ρ.marginalRight = renyiTwoBits (ρ.reindex (Equiv.prodComm I J)).marginalRight := by
  obtain ⟨v,hv⟩ := h
  exact pure_marginal_renyiTwoBits ρ (fun i j => v (i,j)) hv

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

theorem classicalConditioned_hasPureKet (d : D → Bool) (f : F → Bool) :
    HasPureKet (classicalConditioned (Z:=Z) d f) := basisState_hasPureKet _

theorem quantumConditioned_hasPureKet (f : F → Bool) :
    HasPureKet (quantumConditioned (D:=D) (Z:=Z) f) := by
  have hb : HasPureKet (bellDensity (Basis D)) := ⟨_,rfl⟩
  exact ((hb.reindex (sumBasisEquiv D D).symm).tensor (basisState_hasPureKet _)).reindex _

theorem classical_full_entropy_zero (d : D → Bool) (f : F → Bool)
    (U : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z)))
    (hU : IsEncoding U) : renyiTwoBits ((classicalConditioned d f).encode U hU) = 0 :=
  ((classicalConditioned_hasPureKet d f).encode U hU).entropy_zero

end SixBirdsBH.Evaporation
