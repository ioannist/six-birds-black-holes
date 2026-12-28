import SixBirdsBH.Instruments.Projective

/-! STAGED, NOT KERNEL-CHECKED. The hypotheses below are SHARP OPERATOR
coarsenings; preserving one source's outcome distribution is weaker and is not
silently included. Generic block transport will later be instantiated ONLY by
actually derived P56 source blocks. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Exploration.PartnerHistory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
variable {I O K : Type*} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype K]

/-- A complete Kraus refinement of a sharp outcome acts only on its actual
input subspace. This earns right support from the Gram sum, not as a premise. -/
theorem sharp_coarse_kraus_right_support
    (P : CMatrix I I) (hH : Pᴴ=P) (hP : P*P=P)
    (L : K → CMatrix O I) (hL : ∑ k,(L k)ᴴ*L k=P) (k : K) : L k=L k*P := by
  let Q : CMatrix I I := 1-P
  have hQ : Qᴴ=Q := by simp [Q,hH]
  have hQPQ : Q*P*Q=0 := by
    dsimp only [Q]
    calc
      _=P-P*P-P*P+(P*P)*P := by noncomm_ring
      _=0 := by simp only [hP]; noncomm_ring
  let term (j : K) : ℂ := Matrix.trace ((L j*Q)*(L j*Q)ᴴ)
  have hterm (j : K) : 0≤(term j).re :=
    (Complex.le_def.mp (Matrix.posSemidef_self_mul_conjTranspose (L j*Q)).trace_nonneg).1
  have hs : ∑ j,term j=0 := by
    calc
      _=∑ j,Matrix.trace (Q*((L j)ᴴ*L j)*Q) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [term]
        rw [Matrix.trace_mul_comm,Matrix.conjTranspose_mul,hQ]
        simp only [Matrix.mul_assoc]
      _=Matrix.trace (Q*(∑ j,(L j)ᴴ*L j)*Q) := by
        simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum]
      _=0 := by rw [hL,hQPQ,Matrix.trace_zero]
  have hreal : ∑ j,(term j).re=0 := by
    rw [← Complex.re_sum,hs]
    rfl
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm j)).mp hreal k (Finset.mem_univ k)
  have hz : term k=0 := by
    apply Complex.ext
    · exact hk
    · have hi := (Complex.le_def.mp (Matrix.posSemidef_self_mul_conjTranspose (L k*Q)).trace_nonneg).2
      simpa only [term] using hi.symm
  have ha : L k*Q=0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hz
  dsimp only [Q] at ha
  rw [Matrix.mul_sub,Matrix.mul_one] at ha
  exact sub_eq_zero.mp ha

/-- Any supported rectangular Kraus operator transports an E-block identity
into equality of its FULL quantum output. No rank assumption or trace-only
conclusion hides in this transport step. -/
theorem kraus_block_return (E A B : CMatrix I I) (L : CMatrix O I)
    (hE : Eᴴ=E) (hL : L=L*E) (c : ℂ) (hblock : E*A*E=c • (E*B*E)) :
    L*A*Lᴴ=c • (L*B*Lᴴ) := by
  have hLH : Lᴴ=E*Lᴴ := by
    have h := congrArg Matrix.conjTranspose hL
    simpa only [Matrix.conjTranspose_mul,hE] using h
  have erase (X : CMatrix I I) : L*(E*X*E)*Lᴴ=L*X*Lᴴ := by
    calc
      _=(L*E)*X*(E*Lᴴ) := by simp only [Matrix.mul_assoc]
      _=L*X*Lᴴ := by rw [← hL,← hLH]
  calc
    _=L*(E*A*E)*Lᴴ := (erase A).symm
    _=L*(c • (E*B*E))*Lᴴ := by rw [hblock]
    _=c • (L*(E*B*E)*Lᴴ) := by rw [Matrix.mul_smul,Matrix.smul_mul]
    _=c • (L*B*Lᴴ) := by rw [erase B]

/-- A separate sharp outcome coarsening earns right support for EACH original
rectangular Kraus operator. Masking by the visible outcome avoids any assumed
joint Gram decomposition, and keeps the hidden index arbitrary. -/
theorem instrument_sharp_coarse_right_support
    {Ω B : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype B] [DecidableEq B]
    (M : Instrument I O Ω K) (q : Ω → B) (P : B → CMatrix I I)
    (hH : ∀ b,(P b)ᴴ=P b) (hP : ∀ b,P b*P b=P b)
    (hcoarse : ∀ b,(∑ h,if q h=b then (∑ k,(M.op h k)ᴴ*M.op h k) else 0)=P b)
    (h : Ω) (k : K) : M.op h k=M.op h k*P (q h) := by
  classical
  let L : Ω × K → CMatrix O I := fun hk=>if q hk.1=q h then M.op hk.1 hk.2 else 0
  have hgram : ∑ hk,(L hk)ᴴ*L hk=P (q h) := by
    rw [Fintype.sum_prod_type]
    calc
      _=(∑ u,if q u=q h then (∑ j,(M.op u j)ᴴ*M.op u j) else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : q u=q h <;> simp [L,hu]
      _=P (q h) := hcoarse (q h)
  have hr := sharp_coarse_kraus_right_support (P (q h)) (hH _) (hP _) L hgram (h,k)
  simpa only [L,if_pos rfl] using hr

/-- Independent sharp coarsenings suffice: each actual Kraus operator is
right-supported on the product, without assuming a grouped-intersection effect. -/
theorem two_right_supports_product (L : CMatrix O I) (P Q : CMatrix I I)
    (hP : L=L*P) (hQ : L=L*Q) : L=L*(P*Q) := by
  calc
    L=L*Q := hQ
    _=(L*P)*Q := by rw [← hP]
    _=L*(P*Q) := Matrix.mul_assoc _ _ _

#print axioms sharp_coarse_kraus_right_support
#print axioms kraus_block_return
#print axioms instrument_sharp_coarse_right_support
#print axioms two_right_supports_product

/- The separate coarsening theorem above avoids assuming a grouped Gram sum
for the intersection. The original-source application remains a later leaf:
apply it separately to Bell and full-Z projectors, combine right supports,
then instantiate kraus_block_return with the actually derived source blocks.
Source-wise preservation of a Bell distribution is still not this hypothesis. -/
end SixBirdsBH.Exploration.PartnerHistory
