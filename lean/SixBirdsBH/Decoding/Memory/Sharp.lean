import SixBirdsBH.Decoding.Memory.Bound
import SixBirdsBH.Recovery.PhysicalChannels

/-! Sharp capacity at the after-data/before-address cut: store the word in
an actual orthogonal computational basis and use the address coordinate
POVM. This is not a fresh-ancilla, implementation-depth or geometry claim.
The N=0 case and exact-versus-error1/2 and free-full-history boundaries are
kept explicit. All future-accessible records count in the charged carrier. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Decoding.Memory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

abbrev Words (N : Nat) := Fin N → Bool

def basisMemory (N : Nat) (x : Words N) : Density (Words N) := basisState x

def coordinatePOVM (N : Nat) (a : Fin N) : FinitePOVM (Words N) Bool where
  effect b := Matrix.diagonal (fun x => if x a=b then 1 else 0)
  positive b := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro x
    split_ifs <;> norm_num [Complex.le_def]
  complete := by
    ext x y
    by_cases he : x=y
    · subst y
      cases hx : x a <;> simp [Matrix.sum_apply,Fintype.sum_bool,Matrix.diagonal_apply,Matrix.one_apply,hx]
    · simp [Matrix.sum_apply,Fintype.sum_bool,Matrix.diagonal_apply,Matrix.one_apply,he]

theorem actual_basis_memory_coordinate (N : Nat) (x : Words N) (a : Fin N) :
    outcomeProbability (coordinatePOVM N a) true (basisMemory N x)=bitValue (x a) := by
  cases hx : x a <;>
    simp [outcomeProbability,coordinatePOVM,basisMemory,basisState,Density.pure,Matrix.vecMulVec,
      Matrix.trace,Matrix.mul_apply,Matrix.diagonal_apply,bitValue,hx,ite_mul,mul_ite]

theorem sharp_basis_memory_dimension (N : Nat) : Fintype.card (Words N)=2^N := by
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

/-- The reached states are produced by one actual complete identity channel,
with no future-address or source-dependent advice argument. -/
def basisMemoryProcessor (N : Nat) : KrausFamily (Words N) (Words N) Unit :=
  isometryFamily 1 (by simp [IsEncoding])

theorem basis_memory_reachable (N : Nat) (x : Words N) :
    (basisMemoryProcessor N).apply (basisState x)=basisMemory N x := by
  apply density_ext
  simp [basisMemoryProcessor,isometryFamily,KrausFamily.apply,krausMap,basisMemory]

theorem sharp_fixed_future_realizer (N : Nat) :
    (∀x a,outcomeProbability (coordinatePOVM N a) true
      ((basisMemoryProcessor N).apply (basisState x))=bitValue (x a)) ∧
    Fintype.card (Words N)=2^N := by
  refine ⟨?_,sharp_basis_memory_dimension N⟩
  intro x a
  rw [basis_memory_reachable]
  exact actual_basis_memory_coordinate N x a

theorem zero_data_capacity_control : Fintype.card (Words 0)=1 ∧
    (∀x : Words 0,∀a : Fin 0,outcomeProbability (coordinatePOVM 0 a) true (basisMemory 0 x)=bitValue (x a)) := by
  refine ⟨by simp [sharp_basis_memory_dimension],?_⟩
  intro x a
  exact Fin.elim0 a

def fairPOVM : FinitePOVM Unit Bool where
  effect _ := Matrix.diagonal (fun _ => (1/2 : ℂ))
  positive _ := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro x
    norm_num [Complex.le_def]
  complete := by
    ext x y
    cases x
    cases y
    norm_num [Matrix.sum_apply,Fintype.sum_bool,Matrix.diagonal_apply,Matrix.one_apply]

def constantMemory (N : Nat) (_x : Words N) : Density Unit := basisState ()

theorem approximate_half_response (N : Nat) (x : Words N) (a : Fin N) :
    |outcomeProbability fairPOVM true (constantMemory N x)-bitValue (x a)|=1/2 := by
  cases hx : x a <;>
    norm_num [outcomeProbability,fairPOVM,constantMemory,basisState,Density.pure,Matrix.vecMulVec,
      Matrix.trace,Matrix.mul_apply,Matrix.diagonal_apply,bitValue,hx]

theorem half_error_dimension_control (N : Nat) (hN : 0<N) :
    Fintype.card Unit<2^N := by
  change 2^0<2^N
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<(2 : Nat))).mpr hN

/-- With uncharged full-history access the target can be evaluated even
though the declared quantum memory is constant. This is an extra read argument,
not a fixed effect on that one-dimensional memory. -/
def fullHistoryRead (N : Nat) (x : Words N) (a : Fin N) : ℝ := bitValue (x a)

theorem free_history_return (N : Nat) (x : Words N) (a : Fin N) :
    fullHistoryRead N x a=bitValue (x a) := rfl

/-- The full-history readout cannot be represented by valid fixed memory
coordinate effects when the charged memory omits the data-bearing record. -/
theorem free_history_is_not_a_charged_memory_effect (N : Nat) (hN : 0<N) :
    ¬∃E : Fin N → CMatrix Unit Unit,
      (∀a,(E a).PosSemidef) ∧ (∀a,(1-E a).PosSemidef) ∧
      (∀x a,(Matrix.trace (E a*(constantMemory N x).matrix)).re=fullHistoryRead N x a) := by
  rintro ⟨E,hp,hc,hr⟩
  have hh := all_words_effect_memory_dimension N (constantMemory N) E hp hc hr
  exact (not_le_of_gt (half_error_dimension_control N hN)) hh

/-- Uniform classical controller count C and quantum dimension D are BOTH
charged; the effective cq carrier is C×D. Variable branches use the direct-sum
bound in BOUND rather than only the largest quantum branch. -/
theorem uniform_cq_capacity (N : Nat) {C Q : Type*}
    [Fintype C] [DecidableEq C] [Fintype Q] [DecidableEq Q]
    (μ : Words N → Density (C × Q)) (E : Fin N → CMatrix (C × Q) (C × Q))
    (hp : ∀a,(E a).PosSemidef) (hc : ∀a,(1-E a).PosSemidef)
    (hr : ∀x a,(Matrix.trace (E a*(μ x).matrix)).re=bitValue (x a)) :
    2^N≤Fintype.card C*Fintype.card Q := by
  simpa only [Fintype.card_prod] using all_words_effect_memory_dimension N μ E hp hc hr

#print axioms actual_basis_memory_coordinate
#print axioms sharp_fixed_future_realizer
#print axioms zero_data_capacity_control
#print axioms approximate_half_response
#print axioms half_error_dimension_control
#print axioms free_history_return
#print axioms free_history_is_not_a_charged_memory_effect
#print axioms uniform_cq_capacity
end SixBirdsBH.Decoding.Memory
