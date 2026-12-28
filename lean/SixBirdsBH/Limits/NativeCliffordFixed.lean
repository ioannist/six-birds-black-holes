import SixBirdsBH.Limits.NativeMomentWordReturn
import SixBirdsBH.Evaporation.FinalChannelSource.Channels

/-! Actual Clifford-word invariance of the constructed native fixed space.
The extra Clifford single gates are compiled exactly into H/S native words.
The final physical-channel return uses the accepted actual channelWord
realization, without a Clifford-distribution or fixed-space-identification
premise. -/
noncomputable section
open scoped BigOperators Matrix Kronecker RealInnerProductSpace
namespace SixBirdsBH.Limits.NativeCliffordFixed
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open NativeWordSource NativeMomentRepresentation NativeMomentWordReturn

/-- Exact S²=Z on the existing qubit matrices. -/
theorem native_s_square_z : (OneGate.s.matrix)^2=OneGate.z.matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two,OneGate.matrix,SingleClifford.matrix,zMatrix,
      Matrix.mul_apply,Fin.sum_univ_succ]

/-- Exact S³=Sdg, without adding an inverse to the sampled alphabet. -/
theorem native_s_cube_sdg : (OneGate.s.matrix)^3=OneGate.sdg.matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ,OneGate.matrix,SingleClifford.matrix,
      Matrix.mul_apply,Fin.sum_univ_succ]

/-- Exact X=H S² H, with the declared positive Hadamard normalization. -/
theorem native_h_s_square_h_x :
    OneGate.h.matrix*(OneGate.s.matrix)^2*OneGate.h.matrix=OneGate.x.matrix := by
  have hh : hadamardCoefficient*hadamardCoefficient=(1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  rw [native_s_square_z]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [OneGate.matrix,SingleClifford.matrix,zMatrix,xMatrix,
      Matrix.mul_apply,Fin.sum_univ_succ] <;>
    linear_combination 2*hh

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Chronological native compilation of every existing single Clifford gate. -/
def nativeSingleCliffordWord (g : SingleClifford) (q : W) : List (NativeLetter W) :=
  match g with
  | .h => [.single .h q]
  | .s => [.single .s q]
  | .sdg => List.replicate 3 (.single .s q)
  | .x => [.single .h q] ++ List.replicate 2 (.single .s q) ++ [.single .h q]
  | .z => List.replicate 2 (.single .s q)

private theorem singleton_matrix (g : NativeLetter W) : nativeListMatrix [g]=g.matrix := by
  simp only [nativeListMatrix,List.map_cons,List.map_nil,placedWordMatrix,
    NativeLetter.matrix,Matrix.one_mul]

/-- The compiled gate has the actual existing placed Clifford matrix, exactly,
including its phase; no normalizer/distribution recognition is used here. -/
theorem native_single_clifford_word_matrix (g : SingleClifford) (q : W) :
    nativeListMatrix (nativeSingleCliffordWord g q)=(CliffordGate.single g q).matrix := by
  cases g with
  | h =>
    simpa only [nativeSingleCliffordWord] using singleton_matrix (NativeLetter.single .h q)
  | s =>
    simpa only [nativeSingleCliffordWord] using singleton_matrix (NativeLetter.single .s q)
  | sdg =>
    rw [nativeSingleCliffordWord,native_replicate_matrix]
    change (singleLift q OneGate.s.matrix)^3=singleLift q OneGate.sdg.matrix
    rw [←map_pow,native_s_cube_sdg]
  | x =>
    simp only [nativeSingleCliffordWord,native_list_append,singleton_matrix,
      native_replicate_matrix]
    change singleLift q OneGate.h.matrix*
      ((singleLift q OneGate.s.matrix)^2*singleLift q OneGate.h.matrix)=
        singleLift q OneGate.x.matrix
    rw [←map_pow,←map_mul,←map_mul]
    exact congrArg (singleLift q) (by
      simpa only [Matrix.mul_assoc] using native_h_s_square_h_x)
  | z =>
    rw [nativeSingleCliffordWord,native_replicate_matrix]
    change (singleLift q OneGate.s.matrix)^2=singleLift q OneGate.z.matrix
    rw [←map_pow,native_s_square_z]

/-- Native letters realizing an actual typed Clifford gate. -/
def nativeCliffordGateWord : CliffordGate W → List (NativeLetter W)
  | .single g q => nativeSingleCliffordWord g q
  | .cx c t h => [.cx ⟨(c,t),h⟩]

theorem native_clifford_gate_word_matrix (g : CliffordGate W) :
    nativeListMatrix (nativeCliffordGateWord g)=g.matrix := by
  cases g with
  | single g q => exact native_single_clifford_word_matrix g q
  | cx c t h =>
    simpa only [nativeCliffordGateWord] using
      singleton_matrix (NativeLetter.cx ⟨(c,t),h⟩)

/-- Literal chronological native realization of each whole Clifford word. -/
def nativeCliffordWord (w : List (CliffordGate W)) : List (NativeLetter W) :=
  w.flatMap nativeCliffordGateWord

theorem native_clifford_word_matrix (w : List (CliffordGate W)) :
    nativeListMatrix (nativeCliffordWord w)=cliffordCircuitMatrix w := by
  induction w with
  | nil => simp [nativeCliffordWord,nativeListMatrix,placedWordMatrix,cliffordCircuitMatrix]
  | cons g w ih =>
    simp only [nativeCliffordWord,List.flatMap_cons,native_list_append,
      native_clifford_gate_word_matrix,cliffordCircuitMatrix] at *
    rw [ih]

variable [Nonempty W]

/-- Every native-fixed vector is fixed by EVERY existing placed Clifford gate. -/
theorem nativeFixed_cliffordGate_fixed {v : MomentSpace W}
    (hv : v∈nativeFixed (W:=W)) (g : CliffordGate W) :
    twoCopyAction g.matrix g.isClifford.1 v=v := by
  have hn := native_list_fixes_fixed (nativeCliffordGateWord g) hv
  simpa only [nativeListAction,native_clifford_gate_word_matrix] using hn

/-- The same pointwise invariance holds for each actual Clifford word. -/
theorem nativeFixed_cliffordWord_fixed {v : MomentSpace W}
    (hv : v∈nativeFixed (W:=W)) (w : List (CliffordGate W)) :
    twoCopyAction (cliffordCircuitMatrix w) (cliffordCircuit_isClifford w).1 v=v := by
  have hn := native_list_fixes_fixed (nativeCliffordWord w) hv
  simpa only [nativeListAction,native_clifford_word_matrix] using hn

/-- Invariance under the accepted actual representative of every physical
normalizer channel. This is the exact interface consumed by the purity return. -/
theorem nativeFixed_channelUnitary_fixed {v : MomentSpace W}
    (hv : v∈nativeFixed (W:=W)) (C : PhysicalNormalizerChannel W) :
    twoCopyAction (cliffordCircuitMatrix (channelWord C))
      (cliffordCircuit_isClifford (channelWord C)).1 v=v :=
  nativeFixed_cliffordWord_fixed hv (channelWord C)

/-- The invariant representative is linked to the ACTUAL physical channel on
all complex matrices by the accepted channelWord_channel theorem. -/
theorem nativeFixed_physical_channel_return {v : MomentSpace W}
    (hv : v∈nativeFixed (W:=W)) (C : PhysicalNormalizerChannel W) :
    twoCopyAction (cliffordCircuitMatrix (channelWord C))
      (cliffordCircuit_isClifford (channelWord C)).1 v=v ∧
    ∀ M : CMatrix (Basis W) (Basis W),C.val M=
      cliffordCircuitMatrix (channelWord C)*M*(cliffordCircuitMatrix (channelWord C))ᴴ := by
  refine ⟨nativeFixed_channelUnitary_fixed hv C,?_⟩
  intro M
  have h := congrArg (fun D : PhysicalNormalizerChannel W => D.val M) (channelWord_channel C)
  exact h.symm

#print axioms native_s_square_z
#print axioms native_s_cube_sdg
#print axioms native_h_s_square_h_x
#print axioms native_single_clifford_word_matrix
#print axioms native_clifford_gate_word_matrix
#print axioms native_clifford_word_matrix
#print axioms nativeFixed_cliffordGate_fixed
#print axioms nativeFixed_cliffordWord_fixed
#print axioms nativeFixed_channelUnitary_fixed
#print axioms nativeFixed_physical_channel_return
end SixBirdsBH.Limits.NativeCliffordFixed
