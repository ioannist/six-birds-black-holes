import SixBirdsBH.Recovery.PullbackPOVM
import SixBirdsBH.Access.MonogamyBound

/-! Exact effect separation on the COMPLETE charged memory. An address-indexed
continuation must be an actual channel acting on this common memory alone;
all target-bearing future-accessible quantum/classical side information is
included in the carrier. This does not cover free retained history, dense
coding with an uncharged future partner, or an output produced before the cut.
No dimension/orthogonality conclusion occurs as an input field. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Decoding.Memory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Zero positive trace pairing annihilates the actual matrix product.
The proof factors both PSD inputs and earns a zero Frobenius square. -/
theorem positive_trace_zero_product (A B : CMatrix H H)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hz : (Matrix.trace (A*B)).re=0) : A*B=0 := by
  obtain ⟨X,hX⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA
  obtain ⟨Y,hY⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hB
  let C := X*Yᴴ
  have ht : Matrix.trace (C*Cᴴ)=Matrix.trace (A*B) := by
    calc
      _=Matrix.trace (X*B*Xᴴ) := by
        rw [hY]
        simp only [C,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
        congr 1
        noncomm_ring
      _=Matrix.trace ((Xᴴ*X)*B) := Matrix.trace_mul_cycle X B Xᴴ
      _=Matrix.trace (A*B) := by rw [←hX]
  have hp : (C*Cᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose C
  have htr : Matrix.trace (C*Cᴴ)=0 := by
    apply Complex.ext
    · rw [ht]
      exact hz
    · have hh := (Complex.le_def.mp hp.trace_nonneg).2
      simpa using hh.symm
  have hc : C=0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp htr
  calc
    A*B=Xᴴ*(X*Yᴴ)*Y := by rw [hX,hY];noncomm_ring
    _=0 := by change Xᴴ*C*Y=0;rw [hc];simp

theorem effect_zero_action (E : CMatrix H H) (hE : E.PosSemidef)
    (ρ : Density H) (hz : (Matrix.trace (E*ρ.matrix)).re=0) : E*ρ.matrix=0 :=
  positive_trace_zero_product E ρ.matrix hE ρ.positive hz

theorem effect_one_action (E : CMatrix H H) (hEc : (1-E).PosSemidef)
    (ρ : Density H) (ho : (Matrix.trace (E*ρ.matrix)).re=1) : E*ρ.matrix=ρ.matrix := by
  have hz : (Matrix.trace ((1-E)*ρ.matrix)).re=0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,ρ.trace_one,Complex.sub_re,ho]
    norm_num
  have hh := positive_trace_zero_product (1-E) ρ.matrix hEc ρ.positive hz
  rw [Matrix.sub_mul,Matrix.one_mul] at hh
  exact (sub_eq_zero.mp hh).symm

/-- Exact zero/one discrimination by a general binary EFFECT, not only
projectors, forces the two positive source supports to be orthogonal. -/
theorem exact_binary_effect_separation (E : CMatrix H H)
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef) (ρ σ : Density H)
    (hz : (Matrix.trace (E*ρ.matrix)).re=0)
    (ho : (Matrix.trace (E*σ.matrix)).re=1) : ρ.matrix*σ.matrix=0 := by
  have hρ := effect_zero_action E hE ρ hz
  have hσ := effect_one_action E hEc σ ho
  have hr : ρ.matrix*E=0 := by
    have hh := congrArg Matrix.conjTranspose hρ
    simpa only [Matrix.conjTranspose_mul,ρ.positive.isHermitian.eq,hE.isHermitian.eq,
      Matrix.conjTranspose_zero] using hh
  calc
    ρ.matrix*σ.matrix=ρ.matrix*(E*σ.matrix) := by rw [hσ]
    _=(ρ.matrix*E)*σ.matrix := (Matrix.mul_assoc _ _ _).symm
    _=0 := by rw [hr,Matrix.zero_mul]

theorem binary_complement_positive (M : FinitePOVM H Bool) : (1-M.effect true).PosSemidef := by
  have hc : M.effect true+M.effect false=1 := by simpa [Fintype.sum_bool] using M.complete
  have he : 1-M.effect true=M.effect false := by rw [←hc];noncomm_ring
  rw [he]
  exact M.positive false

/-- Actual channels earn the effect and its positivity bounds by Heisenberg
pullback. The future program/measurement is fixed independently of the source. -/
theorem actual_continuation_separation {O K : Type*} [Fintype O] [DecidableEq O] [Fintype K]
    (D : KrausFamily H O K) (M : FinitePOVM O Bool) (ρ σ : Density H)
    (hz : outcomeProbability M true (D.apply ρ)=0)
    (ho : outcomeProbability M true (D.apply σ)=1) : ρ.matrix*σ.matrix=0 := by
  apply exact_binary_effect_separation ((pullbackPOVM D M).effect true)
    ((pullbackPOVM D M).positive true) (binary_complement_positive (pullbackPOVM D M)) ρ σ
  · exact (pullback_probability D M true ρ).trans hz
  · exact (pullback_probability D M true σ).trans ho

#print axioms positive_trace_zero_product
#print axioms effect_zero_action
#print axioms effect_one_action
#print axioms exact_binary_effect_separation
#print axioms binary_complement_positive
#print axioms actual_continuation_separation
end SixBirdsBH.Decoding.Memory
