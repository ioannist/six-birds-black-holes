import SixBirdsBH.Limits.EarlyClassical.Action
import SixBirdsBH.Decoding.PartialCut.ClassicalFrame
import SixBirdsBH.Recovery.CollapseTimes

/-! UNCHECKED until focused receipt: diary-sensitive Z coset on the ORIGINAL
m=1,k=0 classical source and an actual physical current radiation return. -/
noncomputable section
open scoped BigOperators Matrix Kronecker CharTwo
namespace SixBirdsBH.Limits.EarlyClassical
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Decoding.PartialCut
variable {Z : Type*} [Fintype Z] [DecidableEq Z]
abbrev EarlyWires (Z : Type*) := ClassicalWires Unit (Fin 0) Z

def witnessFlags (b : Z→Bool) : EarlyWires Z→Bool :=
  Sum.elim (fun _=>true) (Sum.elim Fin.elim0 b)
def witnessPauli (b : Z→Bool) : Pauli (EarlyWires Z) := zPauli (witnessFlags b)

theorem witness_binary_nonzero (b : Z→Bool) : (witnessPauli b).binary≠0 := by
  intro h
  have hh := congrArg (fun v : BinaryLabel (EarlyWires Z)=>v.2 (.inl ())) h
  norm_num [witnessPauli,witnessFlags,zPauli,Pauli.binary,bitValue] at hh

theorem witness_binary_injective : Function.Injective (fun b : Z→Bool=>(witnessPauli b).binary) := by
  intro b c h
  funext z
  apply bitValue_injective
  exact congrArg (fun v : BinaryLabel (EarlyWires Z)=>v.2 (.inr (.inr z))) h

theorem witness_commuting (b c : Z→Bool) :
    labelPairing (witnessPauli b).binary (witnessPauli c).binary=0 := by
  simp [labelPairing_apply,Pauli.binary,witnessPauli,zPauli,dotProduct,bitValue]

theorem witness_hermitian (b : Z→Bool) :
    (witnessPauli b).matrixᴴ=(witnessPauli b).matrix := by
  apply pauli_no_overlap_hermitian
  · rfl
  · intro w; rfl

theorem witness_flip_pairing (b : Z→Bool) (d : Unit→Bool) (f : Fin 0→Bool) :
    labelPairing (witnessPauli b).binary
      (flipPauli (classicalFlags (Z:=Z) d f)).binary=bitValue (d ()) := by
  simp [labelPairing_apply,Pauli.binary,witnessPauli,witnessFlags,zPauli,flipPauli,
    dotProduct,Fintype.sum_sum_type,classicalFlags,bitValue]
  cases hd:d () <;> simp [hd]

/-- Actual original source eigenvalue, uniform over the original diary
catalogue. The witness is a physical Z product, not a target label. -/
theorem witness_source_eigen (b : Z→Bool) (d : Unit→Bool) (f : Fin 0→Bool) :
    (witnessPauli b).matrix*(classicalConditioned (Z:=Z) d f).matrix=
      (if d () then (-1 : ℂ) else 1) • (classicalConditioned (Z:=Z) d f).matrix := by
  let Q := witnessPauli b
  let P := flipPauli (classicalFlags (Z:=Z) d f)
  let ρ := basisState (zeroWord (EarlyWires Z))
  have hz : Q.matrix*ρ.matrix=ρ.matrix := zPauli_zero_left _
  have hρ : P.matrix*ρ.matrix*P.matrixᴴ=(classicalConditioned (Z:=Z) d f).matrix :=
    congrArg Density.matrix (classicalConditioned_frame d f)
  rw [←hρ]
  cases hd:d () with
  | false =>
    have hc : Q.matrix*P.matrix=P.matrix*Q.matrix := pauli_pairing_zero_commute Q P (by
      change labelPairing (witnessPauli b).binary (flipPauli (classicalFlags d f)).binary=0
      rw [witness_flip_pairing,hd]; rfl)
    simp only [hd,Bool.false_eq_true,if_false,one_smul]
    calc
      _=(Q.matrix*P.matrix)*ρ.matrix*P.matrixᴴ := by simp only [Q,Matrix.mul_assoc]
      _=(P.matrix*Q.matrix)*ρ.matrix*P.matrixᴴ := by rw [hc]
      _=P.matrix*(Q.matrix*ρ.matrix)*P.matrixᴴ := by simp only [Q,Matrix.mul_assoc]
      _=_ := by rw [hz]
  | true =>
    have hc : Q.matrix*P.matrix=-(P.matrix*Q.matrix) := pauli_pairing_one_anticommute Q P (by
      change labelPairing (witnessPauli b).binary (flipPauli (classicalFlags d f)).binary=1
      rw [witness_flip_pairing,hd]; rfl)
    simp only [hd,if_true,neg_one_smul]
    calc
      _=(Q.matrix*P.matrix)*ρ.matrix*P.matrixᴴ := by simp only [Q,Matrix.mul_assoc]
      _=-((P.matrix*Q.matrix)*ρ.matrix*P.matrixᴴ) := by rw [hc]; simp only [neg_mul]
      _=-(P.matrix*(Q.matrix*ρ.matrix)*P.matrixᴴ) := by simp only [Q,Matrix.mul_assoc]
      _=_ := by rw [hz]

variable {n : ℕ} {order : EarlyWires Z≃Fin n}

theorem supported_witness_current_eigen (S : LegalSchedule order) (c : EvaporationClock n)
    (b : Z→Bool) (hs:(pauliAfter (S.compiled c.val) (witnessPauli b)).binary∈
      supportedOn (accessSet (order:=order) c ∅)) (d : Unit→Bool) (f : Fin 0→Bool) :
    (accessPauli (accessSet (order:=order) c ∅) (pauliAfter (S.compiled c.val) (witnessPauli b))).matrix *
      (classicalAccessDensity S c ∅ d f).matrix=
        (if d () then (-1 : ℂ) else 1) • (classicalAccessDensity S c ∅ d f).matrix := by
  rw [classical_access_physical_return]
  exact access_pauli_left_eigen _ _ _ _ _ hs (witness_source_eigen b d f)

/-- A supported member of the actual diary-sensitive coset implies current
radiation recovery on BOTH original inputs. One complete physical POVM then
comes from the proved original-catalogue recovery theorem below. -/
theorem supported_witness_classical_success (S : LegalSchedule order) (c : EvaporationClock n)
    (b : Z→Bool) (hs:(pauliAfter (S.compiled c.val) (witnessPauli b)).binary∈
      supportedOn (accessSet (order:=order) c ∅)) : ClassicalSuccess S c ∅ := by
  intro a a' he
  dsimp only at he
  have h1 := supported_witness_current_eigen S c b hs a.1 a.2
  have h2 := supported_witness_current_eigen S c b hs a'.1 a'.2
  rw [he] at h1
  have hh := congrArg Matrix.trace (h1.symm.trans h2)
  simp only [Matrix.trace_smul,(classicalAccessDensity S c ∅ a'.1 a'.2).trace_one,smul_eq_mul,mul_one] at hh
  funext u
  cases u
  cases ha:a.1 () <;> cases hb:a'.1 ()
  all_goals first | rfl | norm_num [ha,hb] at hh

theorem supported_witness_operational (S : LegalSchedule order) (c : EvaporationClock n)
    (b : Z→Bool) (hs:(pauliAfter (S.compiled c.val) (witnessPauli b)).binary∈
      supportedOn (accessSet (order:=order) c ∅)) : ClassicalOperational S c ∅ :=
  (classical_descriptive_iff_operational S c ∅).mp (supported_witness_classical_success S c b hs)

#print axioms witness_binary_nonzero
#print axioms witness_binary_injective
#print axioms witness_commuting
#print axioms witness_hermitian
#print axioms witness_flip_pairing
#print axioms witness_source_eigen
#print axioms supported_witness_current_eigen
#print axioms supported_witness_classical_success
#print axioms supported_witness_operational
end SixBirdsBH.Limits.EarlyClassical
