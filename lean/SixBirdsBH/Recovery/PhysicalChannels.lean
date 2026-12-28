import SixBirdsBH.Recovery.CoherentInitial

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {I O T : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype T] [DecidableEq T]

/-- Prepare one actual basis ancilla, with the physical register order
specified by e. This is a rectangular isometric channel on every input. -/
def appendBasisFamily (e : I ≃ (O × T)) (t : T) : KrausFamily O I Unit where
  op _ i o := if e i=(o,t) then 1 else 0
  complete := by
    ext o p
    change (∑ _ : Unit,∑ i : I,star (if e i=(o,t) then (1 : ℂ) else 0)*
      (if e i=(p,t) then 1 else 0))=(1 : CMatrix O O) o p
    simp only [Fintype.sum_unique]
    simp [Equiv.apply_eq_iff_eq_symm_apply,apply_ite,ite_mul,mul_ite,
      Matrix.one_apply,Equiv.symm_apply_eq,e.symm.injective.eq_iff,Prod.mk.injEq]
    by_cases h : o=p <;> simp_all [eq_comm]


theorem appendBasisFamily_reference {R : Type*} [Fintype R] [DecidableEq R]
    (e : I ≃ (O × T)) (t : T) (ρ : Density (R × O)) :
    (((appendBasisFamily e t).withReference R).apply ρ).reindex (referenceTraceChart R e)=
      ρ.tensor (basisState t) := by
  apply density_ext
  ext ⟨⟨r,o⟩,u⟩ ⟨⟨s,p⟩,v⟩
  change (((appendBasisFamily e t).withReference R).apply ρ).matrix
    (r,e.symm (o,u)) (s,e.symm (p,v))= _
  rw [KrausFamily.withReference_entry]
  by_cases hu : u=t <;> by_cases hv : v=t <;>
    simp [hu,hv,eq_comm,appendBasisFamily,Prod.mk.injEq,apply_ite,ite_mul,mul_ite,basisState,
    Density.tensor,Density.pure,Matrix.vecMulVec,referenceTraceChart] <;> simp_all [eq_comm]

/-- A specified physical isometry as a one-operator complete channel. -/
def isometryFamily (U : CMatrix O I) (hU : IsEncoding U) : KrausFamily I O Unit where
  op _ := U
  complete := by simpa only [Fintype.sum_unique] using hU

theorem isometryFamily_apply (U : CMatrix I I) (hU : IsEncoding U) (ρ : Density I) :
    (isometryFamily U hU).apply ρ=ρ.encode U hU := by
  apply density_ext
  simp [KrausFamily.apply,krausMap,isometryFamily,Density.encode]

theorem isometryFamily_reference {R : Type*} [Fintype R] [DecidableEq R]
    (U : CMatrix I I) (hU : IsEncoding U) (ρ : Density (R × I)) :
    ((isometryFamily U hU).withReference R).apply ρ=
      ρ.encode ((1 : CMatrix R R) ⊗ₖ U) (local_product_isometry 1 U (by simp [IsEncoding]) hU) := by
  apply density_ext
  simp [KrausFamily.apply,krausMap,isometryFamily,KrausFamily.withReference,Density.encode]

variable {K G : Type*} [Fintype K] [Fintype G] [DecidableEq G] [Nonempty G]

/-- A physical uniform mixture: every branch's Kraus operators carry the
actual inverse-square-root weight. The index is hidden from the decoder. -/
def uniformFamily (M : G → KrausFamily I O K) : KrausFamily I O (G × K) where
  op p := bellCoefficient G • (M p.1).op p.2
  complete := by
    have hs (g : G) : (∑ k,(bellCoefficient G • (M g).op k)ᴴ*(bellCoefficient G • (M g).op k))=
        (Fintype.card G : ℂ)⁻¹ • (1 : CMatrix I I) := by
      simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      have hw : bellCoefficient G*star (bellCoefficient G)=(Fintype.card G : ℂ)⁻¹ := bellCoefficient_sq G
      rw [hw,← Finset.smul_sum,(M g).complete]
    rw [Fintype.sum_prod_type]
    change (∑ g,∑ k,(bellCoefficient G • (M g).op k)ᴴ*(bellCoefficient G • (M g).op k))= _
    simp_rw [hs]
    have hn : (Fintype.card G : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,mul_inv_cancel₀ hn,one_smul]

theorem uniformFamily_map (M : G → KrausFamily I O K) (P : CMatrix I I) :
    krausMap (uniformFamily M).op P=(Fintype.card G : ℂ)⁻¹ • ∑ g,krausMap (M g).op P := by
  simp only [krausMap,uniformFamily,Fintype.sum_prod_type,Matrix.conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hw : bellCoefficient G*star (bellCoefficient G)=(Fintype.card G : ℂ)⁻¹ := bellCoefficient_sq G
  simp only [← Finset.smul_sum]
  rw [mul_comm (star (bellCoefficient G)),hw]

/-- The mixture acts on the whole joint state with the reference untouched. -/
theorem uniformFamily_reference {R : Type*} [Fintype R] [DecidableEq R]
    (M : G → KrausFamily I O K) (ρ : Density (R × I)) :
    (((uniformFamily M).withReference R).apply ρ).matrix=
      (Fintype.card G : ℂ)⁻¹ • ∑ g,((M g).withReference R |>.apply ρ).matrix := by
  have he : ((uniformFamily M).withReference R).op=
      (uniformFamily (fun g => (M g).withReference R)).op := by
    funext p
    change (1 : CMatrix R R) ⊗ₖ (bellCoefficient G • (M p.1).op p.2)=
      bellCoefficient G • ((1 : CMatrix R R) ⊗ₖ (M p.1).op p.2)
    exact Matrix.kronecker_smul _ _ _
  change krausMap _ ρ.matrix= _
  rw [he,uniformFamily_map]
  rfl

end SixBirdsBH.Recovery
