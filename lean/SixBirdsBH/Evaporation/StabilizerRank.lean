import SixBirdsBH.Evaporation.StabilizerCut
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.ZMod.Basic

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {W : Type*} [Fintype W] [DecidableEq W]

def coefficientEquiv (W : Type*) : (W → ZMod 2) ≃ (W → Bool) :=
  Equiv.piCongrRight (fun _ => (show ZMod 2 ≃ Bool from finTwoEquiv))

theorem qubitZ_add (a b : ZMod 2) :
    qubitPauli false (finTwoEquiv (a+b)) =
      qubitPauli false (finTwoEquiv a) * qubitPauli false (finTwoEquiv b) := by
  have hf : finTwoEquiv (a+b) = (finTwoEquiv a ^^ finTwoEquiv b) := by
    fin_cases a <;> fin_cases b <;> decide
  rw [hf]
  cases finTwoEquiv a <;> cases finTwoEquiv b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [qubitPauli,zMatrix,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]

theorem zPauli_add (v w : W → ZMod 2) :
    (zPauli (coefficientEquiv W (v+w))).matrix =
      (zPauli (coefficientEquiv W v)).matrix * (zPauli (coefficientEquiv W w)).matrix := by
  simp only [zPauli_matrix]
  rw [← FiniteTensor.matrix_mul]
  congr 1
  funext i
  exact qubitZ_add (v i) (w i)

def transportedCoefficient (word : List (CliffordGate W)) (v : W → ZMod 2) :
    CMatrix (Basis W) (Basis W) :=
  cliffordCircuitMatrix word * (zPauli (coefficientEquiv W v)).matrix *
    (cliffordCircuitMatrix word)ᴴ

theorem transportedCoefficient_zero (word : List (CliffordGate W)) :
    transportedCoefficient word 0 = 1 := by
  have hz : (zPauli (coefficientEquiv W (0 : W → ZMod 2))).TrivialBits := by
    constructor <;> intro w <;> rfl
  unfold transportedCoefficient
  rw [Pauli.matrix_of_trivial _ hz]
  simp only [zPauli,phase,Fin.val_zero,pow_zero,one_smul,Matrix.mul_one]
  exact mul_eq_one_comm.mp (cliffordCircuit_isClifford word).1

theorem transportedCoefficient_add (word : List (CliffordGate W)) (v w : W → ZMod 2) :
    transportedCoefficient word (v+w) = transportedCoefficient word v * transportedCoefficient word w := by
  have hu : (cliffordCircuitMatrix word)ᴴ * cliffordCircuitMatrix word = 1 :=
    (cliffordCircuit_isClifford word).1
  unfold transportedCoefficient
  rw [zPauli_add]
  calc
    _ = cliffordCircuitMatrix word * (zPauli (coefficientEquiv W v)).matrix *
        ((cliffordCircuitMatrix word)ᴴ * cliffordCircuitMatrix word) *
        (zPauli (coefficientEquiv W w)).matrix * (cliffordCircuitMatrix word)ᴴ := by
      rw [hu]
      noncomm_ring
    _ = _ := by noncomm_ring

variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

/-- Locality of an actual tensor Pauli is equivalent to trivial complement
bits. The backward proof uses the real partial trace and nonzero isometry. -/
theorem pauli_radiation_local_iff (p : Pauli (R ⊕ B)) :
    p.rightPart.TrivialBits ↔ ∃ A : CMatrix (Basis R) (Basis R),
      relocate (sumBasisEquiv R B) p.matrix = A ⊗ₖ (1 : CMatrix (Basis B) _) := by
  constructor
  · intro hp
    exact ⟨p.leftPart.matrix,by rw [Pauli.split_matrix,rightPauli_identity _ hp]⟩
  · rintro ⟨A,hA⟩
    by_contra hp
    have ht := congrArg partialTraceRight hA
    rw [pauli_cut_trace,if_neg hp,partialTrace_kronecker,Matrix.trace_one] at ht
    have hd : (Fintype.card (Basis B) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hzero : A=0 := (smul_eq_zero.mp ht.symm).resolve_left hd
    rw [hzero,Matrix.zero_kronecker] at hA
    have hpm : p.matrix=0 := by
      apply relocate_injective (sumBasisEquiv R B)
      simpa [relocate] using hA
    have hi := p.isometry
    change p.matrixᴴ*p.matrix=1 at hi
    rw [hpm] at hi
    have hh := congrArg (fun M : CMatrix (Basis (R ⊕ B)) _ =>
      M (zeroWord _) (zeroWord _)) hi
    norm_num at hh

/-- Independently defined support carrier: the transported operator acts as
identity on the full complement. Its vector-space laws are derived below. -/
def coefficientSupport (word : List (CliffordGate (R ⊕ B))) :
    Submodule (ZMod 2) ((R ⊕ B) → ZMod 2) where
  carrier := {v | ∃ A : CMatrix (Basis R) (Basis R),
    relocate (sumBasisEquiv R B) (transportedCoefficient word v) = A ⊗ₖ (1 : CMatrix (Basis B) _)}
  zero_mem' := ⟨1,by rw [transportedCoefficient_zero,relocate_one,Matrix.one_kronecker_one]⟩
  add_mem' := by
    rintro v w ⟨A,hA⟩ ⟨C,hC⟩
    refine ⟨A*C,?_⟩
    rw [transportedCoefficient_add,relocate_mul,hA,hC,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  smul_mem' := by
    intro c v hv
    have hc : c=0 ∨ c=1 := by fin_cases c <;> simp
    rcases hc with rfl | rfl
    · exact ⟨1,by rw [zero_smul,transportedCoefficient_zero,relocate_one,Matrix.one_kronecker_one]⟩
    · simpa only [one_smul] using hv

theorem coefficientSupport_mem (word : List (CliffordGate (R ⊕ B))) (v : (R ⊕ B) → ZMod 2) :
    v ∈ coefficientSupport word ↔ coefficientEquiv (R ⊕ B) v ∈ supportedZ word := by
  change (∃ A : CMatrix (Basis R) (Basis R),
    relocate (sumBasisEquiv R B) (transportedCoefficient word v) = A ⊗ₖ 1) ↔ _
  unfold transportedCoefficient
  rw [stabilizerFamily_conjugation]
  simpa only [supportedZ,Finset.mem_filter,Finset.mem_univ,true_and] using
    (pauli_radiation_local_iff (stabilizerFamily word (coefficientEquiv (R ⊕ B) v))).symm

def supportCoefficientEquiv (word : List (CliffordGate (R ⊕ B))) :
    coefficientSupport word ≃ {z // z ∈ supportedZ word} where
  toFun v := ⟨coefficientEquiv (R ⊕ B) v.val,(coefficientSupport_mem word v.val).mp v.property⟩
  invFun z := ⟨(coefficientEquiv (R ⊕ B)).symm z.val,
    (coefficientSupport_mem word _).mpr (by simpa using z.property)⟩
  left_inv v := by apply Subtype.ext; exact (coefficientEquiv _).symm_apply_apply _
  right_inv z := by apply Subtype.ext; exact (coefficientEquiv _).apply_symm_apply _

theorem supportedZ_card_pow (word : List (CliffordGate (R ⊕ B))) :
    (supportedZ word).card = 2 ^ Module.finrank (ZMod 2) (coefficientSupport word) := by
  classical
  letI := Fintype.ofFinite (coefficientSupport word)
  letI : Fintype {z // z ∈ supportedZ word} := Fintype.ofFinite _
  have hc : Fintype.card (coefficientSupport word) = (supportedZ word).card := by
    exact (Fintype.card_congr (supportCoefficientEquiv word)).trans (Fintype.card_coe _)
  rw [← hc,Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card]

/-- General integral stabilizer cut-entropy theorem on the actual circuit
output. Support dimension is constructed from actual operator locality. -/
theorem stabilizerRadiation_entropy_rank (word : List (CliffordGate (R ⊕ B))) :
    renyiTwoBits (stabilizerRadiation word) = (Fintype.card R : ℝ) -
      Module.finrank (ZMod 2) (coefficientSupport word) := by
  rw [stabilizerRadiation_entropy,supportedZ_card_pow,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  simp [hlog]

theorem stabilizer_support_rank_le (word : List (CliffordGate (R ⊕ B))) :
    Module.finrank (ZMod 2) (coefficientSupport word) ≤ Fintype.card R := by
  have h := renyiTwoBits_nonneg (stabilizerRadiation word)
  rw [stabilizerRadiation_entropy_rank] at h
  exact_mod_cast sub_nonneg.mp h

theorem stabilizerRadiation_integral (word : List (CliffordGate (R ⊕ B))) :
    ∃ s : ℕ, s ≤ Fintype.card R ∧ renyiTwoBits (stabilizerRadiation word) = s := by
  refine ⟨Fintype.card R - Module.finrank (ZMod 2) (coefficientSupport word),Nat.sub_le _ _,?_⟩
  rw [stabilizerRadiation_entropy_rank,Nat.cast_sub (stabilizer_support_rank_le word)]

end SixBirdsBH.Evaporation
