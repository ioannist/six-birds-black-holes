import SixBirdsBH.Instruments.Projective
import SixBirdsBH.Recovery.BellMixtures

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
variable {I A R : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R] [Nonempty R]

def projectionPOVM (P : CMatrix I I) (hp : P.PosSemidef) (hi : P*P=P) : FinitePOVM I Bool where
  effect b := if b then P else 1-P
  positive b := by
    cases b
    · have he : (1-P)ᴴ*(1-P)=1-P := by
        rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hp.isHermitian.eq]
        calc
          _=1-P-P+P*P := by noncomm_ring
          _=_ := by rw [hi]; noncomm_ring
      rw [← he]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    · exact hp
  complete := by simp

theorem projectionPOVM_projective (P : CMatrix I I) (hp : P.PosSemidef) (hi : P*P=P) (b : Bool) :
    (projectionPOVM P hp hi).effect b*(projectionPOVM P hp hi).effect b=(projectionPOVM P hp hi).effect b := by
  cases b
  · change (1-P)*(1-P)=1-P
    calc
      _=1-P-P+P*P := by noncomm_ring
      _=_ := by rw [hi]; noncomm_ring
  · exact hi

theorem bell_overlap_one (ρ : Density (R × R))
    (h : (Matrix.trace ((bellDensity R).matrix*ρ.matrix)).re=1) : ρ=bellDensity R := by
  let P := (bellDensity R).matrix
  have hi : P*P=P := (show HasPureKet (bellDensity R) from ⟨_,rfl⟩).idempotent
  have hs : P*ρ.matrix*P=ρ.matrix :=
    projective_certain_action (projectionPOVM P (bellDensity R).positive hi)
      (projectionPOVM_projective P (bellDensity R).positive hi) true ρ h
  apply density_bell_shape ρ ((Fintype.card R : ℂ)⁻¹*(Fintype.card R : ℂ)⁻¹ *
    ∑ a : R,∑ b : R,ρ.matrix (b,b) (a,a))
  intro r s o p
  conv_lhs => rw [← hs]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type]
  change (∑ a,∑ b,(∑ c,∑ d,(bellDensity R).matrix (r,o) (c,d)*ρ.matrix (c,d) (a,b))*
    (bellDensity R).matrix (a,b) (s,p))=_
  simp_rw [bell_density_entry]
  by_cases hr : r=o <;> by_cases hs : s=p <;>
    simp [hr,hs,ite_mul,mul_ite,← Finset.mul_sum,← Finset.sum_mul] <;> ring

/-- A Bell marginal forces product structure for every positive joint density;
the whole state is not assumed pure. -/
theorem bell_marginal_product (ρ : Density (A × (R × R)))
    (h : (ρ.reindex (Equiv.prodComm A (R × R))).marginalRight=bellDensity R) :
    ρ=ρ.marginalRight.tensor (bellDensity R) := by
  classical
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp ρ.positive
  let L := Bᴴ
  have hL : ρ.matrix=L*Lᴴ := by simpa only [L,Matrix.conjTranspose_conjTranspose] using hB
  let T : CMatrix (R × R) (A × (A × (R × R))) := fun ro aj => L (aj.1,ro) aj.2
  have hT : T*Tᴴ=(bellDensity R).matrix := by
    rw [← h]
    ext ⟨r,o⟩ ⟨s,p⟩
    change (∑ aj : A × (A × (R × R)),L (aj.1,(r,o)) aj.2 * star (L (aj.1,(s,p)) aj.2))=
      ∑ a,ρ.matrix (a,(r,o)) (a,(s,p))
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [hL,Matrix.mul_apply]
    rfl
  obtain ⟨ξ,hξ⟩ := bell_projection_rows T hT
  let z (a b : A) : ℂ := ∑ j,ξ (a,j)*star (ξ (b,j))
  have he (a b : A) (r o s p : R) :
      ρ.matrix (a,(r,o)) (b,(s,p))=if r=o ∧ s=p then z a b else 0 := by
    rw [hL,Matrix.mul_apply]
    have hh (a : A) (r o : R) (j : A × (R × R)) : L (a,(r,o)) j=if r=o then ξ (a,j) else 0 :=
      hξ r o (a,j)
    simp only [Matrix.conjTranspose_apply,hh]
    by_cases hr : r=o <;> by_cases hs : s=p <;> simp [hr,hs,z]
  have hm (a b : A) : ρ.marginalRight.matrix a b=(Fintype.card R : ℂ)*z a b := by
    simp [Density.marginalRight,partialTraceRight,Fintype.sum_prod_type,he]
  apply density_ext
  ext ⟨a,r,o⟩ ⟨b,s,p⟩
  rw [he]
  simp only [Density.tensor,Matrix.kronecker_apply,hm,bell_density_entry]
  have hn : (Fintype.card R : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases hr : r=o <;> by_cases hs : s=p <;> simp [hr,hs,hn] <;> field_simp

end SixBirdsBH.Access
