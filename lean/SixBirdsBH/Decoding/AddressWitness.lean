import SixBirdsBH.Decoding.Address
import SixBirdsBH.Decoding.Memory.Sharp
import SixBirdsBH.Recovery.MeasurePrepare

/-! A literal positive Correct program for the actual controlled-address
source. The data memory is the charged word carrier; each future address
selects one total complete lookup-output channel. No memory-response or
orthogonality conclusion is a field. This sharpness is at the cut only:
no claim about full hardware/dilation peak, gate counts, coherent reference
recovery or existing uncharged full-history languages is made. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Decoding.AddressWitness
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.Memory
open SixBirdsBH.Decoding.Address

theorem coordinate_projective (N : Nat) (a : Fin N) (b : Bool) :
    (coordinatePOVM N a).effect b*(coordinatePOVM N a).effect b=(coordinatePOVM N a).effect b := by
  change Matrix.diagonal (fun x : Words N => if x a=b then (1 : ℂ) else 0)*
    Matrix.diagonal (fun x : Words N => if x a=b then (1 : ℂ) else 0)=_
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext x
  by_cases hx : x a=b <;> simp [hx]

theorem coordinate_basis_probability (N : Nat) (x : Words N) (a : Fin N) (b : Bool) :
    outcomeProbability (coordinatePOVM N a) b (basisMemory N x)=if x a=b then 1 else 0 := by
  cases b
  · have hh := outcomeProbability_sum (coordinatePOVM N a) (basisMemory N x)
    rw [Fintype.sum_bool,actual_basis_memory_coordinate] at hh
    cases hx : x a <;> simp [Memory.bitValue,hx] at hh ⊢ <;> linarith
  · simpa [Memory.bitValue] using actual_basis_memory_coordinate N x a

/-- A fixed complete physical output map on EVERY memory density, with an
ordinary Bool output and hidden finite Kraus labels (no source oracle). -/
def lookupFamily (N : Nat) (a : Fin N) : KrausFamily (Words N) Bool (Bool × Words N) :=
  measurePrepareFamily (coordinatePOVM N a) (coordinate_projective N a) id

theorem actual_lookup_basis_output (N : Nat) (x : Words N) (a : Fin N) :
    (lookupFamily N a).apply (basisMemory N x)=basisState (x a) := by
  apply density_ext
  change krausMap (measurePrepareFamily (coordinatePOVM N a) (coordinate_projective N a) id).op
    (basisMemory N x).matrix=(basisState (x a)).matrix
  rw [measurePrepare_map]
  simp_rw [trace_effect_real,coordinate_basis_probability]
  cases hx : x a <;> simp [hx,Fintype.sum_bool]

theorem actual_bitPOVM_basis (b : Bool) :
    outcomeProbability Address.bitPOVM true (basisState b)=Memory.bitValue b := by
  cases b <;> norm_num [Address.bitPOVM,outcomeProbability,basisState,Density.pure,
    Matrix.vecMulVec,Matrix.trace,Matrix.mul_apply,Fintype.sum_bool,Memory.bitValue]

/-- One address-blind actual data channel and fixed address-indexed output
channels satisfy the original source/diary contract on EVERY physical history.
For n=0 the continuation still has its Fin1 address/marker argument and runs
AFTER the data cut; no early-output or uncharged-port protocol is inferred. -/
theorem literal_positive_Correct (n : Nat) :
    Address.Correct n (basisMemoryProcessor (n+1)) (fun a => lookupFamily (n+1) a) := by
  intro h
  rw [actual_prefix_source_return,basis_memory_reachable,actual_lookup_basis_output,
    original_diary_from_actual_output]
  exact actual_bitPOVM_basis (diary n h)

theorem same_carrier_cut_capacity (n : Nat) : Fintype.card (Data n)=2^(n+1) :=
  sharp_basis_memory_dimension (n+1)

/-- Positive nonemptiness and sharp cut capacity use the SAME complete
program and actual controlled source, not a desired response field. -/
theorem actual_source_positive_and_sharp (n : Nat) :
    Address.Correct n (basisMemoryProcessor (n+1)) (fun a => lookupFamily (n+1) a) ∧
    Fintype.card (Data n)=2^(n+1) :=
  ⟨literal_positive_Correct n,same_carrier_cut_capacity n⟩

#print axioms coordinate_projective
#print axioms actual_lookup_basis_output
#print axioms actual_bitPOVM_basis
#print axioms literal_positive_Correct
#print axioms same_carrier_cut_capacity
#print axioms actual_source_positive_and_sharp
end SixBirdsBH.Decoding.AddressWitness
