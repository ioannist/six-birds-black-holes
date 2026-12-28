import SixBirdsBH.Recovery.QuantumChannel

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {R A : Type*} [Fintype R] [DecidableEq R] [Nonempty R] [Fintype A] [DecidableEq A]

def referenceBlock (ρ : Density (R × A)) (r s : R) : CMatrix A A :=
  fun a b => ρ.matrix (r,a) (s,b)

/-- The full encoded operator response read from the original Ref/access
state, with ordinary Choi normalization. Off-diagonal logical inputs remain. -/
def encodedOperator (ρ : Density (R × A)) (P : CMatrix R R) : CMatrix A A :=
  (Fintype.card R : ℂ) • ∑ r,∑ s,P r s • referenceBlock ρ r s

theorem krausMap_smul {I O K : Type*} [Fintype I] [Fintype K]
    (Kraus : K → CMatrix O I) (c : ℂ) (P : CMatrix I I) :
    krausMap Kraus (c • P)=c • krausMap Kraus P := by
  simp [krausMap,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

theorem krausMap_sum {I O K T : Type*} [Fintype I] [Fintype K] [Fintype T]
    (Kraus : K → CMatrix O I) (P : T → CMatrix I I) :
    krausMap Kraus (∑ t,P t)=∑ t,krausMap Kraus (P t) := by
  simp only [krausMap,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_comm

theorem bell_density_entry (r s o p : R) :
    (bellDensity R).matrix (r,o) (s,p)=if r=o ∧ s=p then (Fintype.card R : ℂ)⁻¹ else 0 := by
  by_cases hr : r=o <;> by_cases hs : s=p <;>
    simp [bellDensity,Density.pure,Matrix.vecMulVec,bellKet,hr,hs,bellCoefficient_sq]

theorem encodedOperator_bell (P : CMatrix R R) : encodedOperator (bellDensity R) P=P := by
  ext o p
  have hn : (Fintype.card R : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [encodedOperator,referenceBlock,Matrix.smul_apply,Matrix.sum_apply,
    bell_density_entry,ite_and,mul_ite,ite_mul,hn,mul_comm,mul_left_comm]

theorem KrausFamily.referenceBlock_apply {O K : Type*} [Fintype O] [DecidableEq O] [Fintype K]
    (M : KrausFamily A O K) (ρ : Density (R × A)) (r s : R) :
    krausMap M.op (referenceBlock ρ r s)=referenceBlock ((M.withReference R).apply ρ) r s := by
  ext o p
  rw [show referenceBlock ((M.withReference R).apply ρ) r s o p=
    ((M.withReference R).apply ρ).matrix (r,o) (s,p) from rfl,M.withReference_entry]
  simp only [krausMap,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    referenceBlock,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact Finset.sum_comm

theorem KrausFamily.encodedOperator_apply {O K : Type*} [Fintype O] [DecidableEq O] [Fintype K]
    (M : KrausFamily A O K) (ρ : Density (R × A)) (P : CMatrix R R) :
    krausMap M.op (encodedOperator ρ P)=encodedOperator ((M.withReference R).apply ρ) P := by
  simp only [encodedOperator,krausMap_smul,krausMap_sum,M.referenceBlock_apply]

theorem KrausFamily.recovery_left_inverse {K : Type*} [Fintype K]
    (M : KrausFamily A R K) (ρ : Density (R × A))
    (hM : (M.withReference R).apply ρ=bellDensity R) (P : CMatrix R R) :
    krausMap M.op (encodedOperator ρ P)=P := by
  rw [M.encodedOperator_apply,hM,encodedOperator_bell]

/-- A nonzero lost logical operator excludes every finite Kraus recovery,
without a supplied decoupling-necessity recognition theorem. -/
theorem coherent_kernel_obstruction (ρ : Density (R × A)) (P : CMatrix R R)
    (hP : P≠0) (hz : encodedOperator ρ P=0) : ¬CoherentRecovery ρ := by
  rintro ⟨k,M,hM⟩
  have hh := M.recovery_left_inverse ρ hM P
  rw [hz] at hh
  have hzero : krausMap M.op (0 : CMatrix A A)=0 := by simp [krausMap]
  exact hP (hzero.symm.trans hh).symm

end SixBirdsBH.Recovery
